# Reparse the rows at a byte edit

An accent in the first of 64 identical uses moves an unbound-name warning
from byte 128 to 130. Changing the header then removes the warning at 130.
The [original editor](text-replacement.md) parses 132 bytes on each step.
The indexed editor parses six and two. It renders no bytes of the last
row during either edit and resolves the use under the new header when
asked for its current meaning.

## Which bytes can be skipped?

Keep the one-byte scope header separately and index the concrete lines by
their UTF-8 width including LF. A [partition](../../Applications/Incremental/Partition.lean)
returns a left tree, one item with its local offset and a right tree.
At an exact boundary choose the item on the right. EOF is a separate
gap. `Tree.Valid.partition` proves reconstruction, offset, validity of
both trees and a bound by the current height for an in-range offset.
`covering_eq` gives the same lookup without copying either path.

For an in-bounds request, [split twice](../../Examples/StyleWindow.lean)
on the old tree, at the start and the exclusive end of the replaced range.
Keep complete rows before the first split and after the second. Drop the
interior, even when it contains many records. Recognize the leading part
of the start record, the paste and the trailing part of the stop record
together. Supply the original two header bytes to the local recognizer
when the start lies in the body or at EOF. Otherwise the changed header
is part of the fragment itself. Rebuild the parsed rows and join the two
surviving trees around them.

The [framing lemmas](../../Examples/StyleFraming.lean) justify this rule.

* `canonical` characterizes successful recognition by exact encoding
  and LF-free rendered lines. A caller can construct a single line with
  comment LF followed by x that renders just like two uses. The theorem
  about histories starts from a recognized source.
* `front` peels complete rows after an intact header. `framed` peels a
  suffix only behind an LF. Both preserve rejection and the recognizer's
  final exact byte comparison. At EOF the fragment itself must pass that
  comparison, so deleting just the last LF still fails.
* The old encoding is valid UTF-8. `boundary` equates decoding either
  side of a cut with checking for EOF or a leading byte there.
  `Frame.boundary_eq` uses just the first byte of the trailing fragment.
  Both cuts and the inserted bytes must pass. A zero-length edit in
  the middle of é fails even though the complete output is unchanged.

**Stopping one record too early changes the answer.** In `-\nx\nx\n`
select byte 4 and insert x there. Treating byte 4 as the beginning of
a reusable suffix gives the local recognizer `-\nx`, which fails.
Including the stop record gives `-\nxx\n`. The edit succeeds and the
original x becomes comment text, retiring the selection. In the other
direction, inserting LF before a question mark hidden in a comment
exposes an invalid opcode. Keeping the old parse of that text would
miss the error.

## What depends on the header?

The [indexed editor](../../Examples/StyleReparse.lean) stores lines
independently of the binding. On success it transports the mark with the
same byte edit and checks that its new position has local offset zero
in a body record. `search_eq` compares this with the original linear
ordinal scan. A live read performs one such search and prepares exactly
one line with the current scope. `read_eq` proves agreement with a freshly
built diagnostic index. A header change from 0 to 1 leaves the byte and
the empty warning list unchanged but changes a named use from false to
true. A cached block for such a use would require revalidation. This
choice serves one focus. A search for the next warning anywhere would
need a different cost comparison.

`reparse_eq` equates the local parser with full cut checking, splicing
and recognition. `update_eq` and `history` project the indexed steps to
the original editor. `correct` composes that result with the independent
spliced marks and full report for every finite history, including stale
and malformed requests. Thus revision, status, bytes, selected occurrence,
line, compiled block and focused diagnostics all agree at every prefix.
Projection by flattening is for proofs. A caller exporting the whole file
can collect its rows with `Index.collect` and serialize them in order.

## Costs on the checked traces

The [cases and counters](../../Examples/StyleReparseCases.lean) separate
editing from reading. Each pair below gives the indexed and original
counts respectively. The first two columns apply only to the indexed
editor. Paths count visits in both partitions. Copies count internal
nodes created by glue in those paths, including discarded sides.

| Request | Paths | Copies | Endpoint / old file bytes | Local / full recognition bytes | New indexed rows | Role visits / linear scan |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Accent in first of 64 uses | 14 | 10 | 4 / 130 | 6 / 132 | 1 | 8 / 64 |
| Bind x after accent | 0 | 0 | 4 / 132 | 2 / 132 | 0 | 8 / 64 |
| Delete 126 bytes from byte 3 of original | 14 | 10 | 4 / 130 | 4 / 4 | 1 | 0 / 0 |
| Prepend 64 uses to two | 4 | 0 | 4 / 6 | 132 / 134 | 65 | 2 / 66 |
| Split é in accented pair | 4 | 0 | 8 / 8 | 0 / 0 | 0 | 0 / 0 |
| Invalid second opcode in accented pair | 4 | 0 | 4 / 8 | 4 / 8 | 0 | 0 / 0 |
| Insert x at 132 after 64 separate prepends | 130 | 126 | 4 / 134 | 5 / 135 | 1 | 2 / 66 |

The two endpoints charge the whole record twice when both cuts are
in it. They exclude generating the two-byte header constant per split
when cutting body rows. Taking and dropping each record walks its local
prefix twice and copies that prefix once. Forming the fragment copies
its header, left part and paste as list prefixes. Recognition splits
the submitted bytes, decodes the header and rows, then on success
re-encodes and compares the entire fragment. In the accent case one
body row reaches parsing locally and 64 do globally. On the header flip
the counts are zero and 64. The malformed opcode reaches one row locally
and two globally. A failed parse adds no rows. An invalid cut avoids
recognition altogether. Both editors check paste validity after the
two old cuts pass.

For comparison the original renders all old bytes on a current request
even to check bounds. For the 130-byte accent input its old prefix and
suffix decodes receive 3 and 127 bytes. Splicing converts 130 old and
two inserted bytes to arrays, extracts 3 and 127, combines the pieces
and materializes 132 bytes for full recognition. The indexed bounds
check uses the root width and the header size. Stale requests skip
both paths. Translating a surviving suffix mark also takes the paste
length in either editor.

For a successful fragment of m body rows the paired builder creates m
leaves and, for nonempty input, m minus one internal nodes. It traverses
the parsed lines for widths and constructs lists of trees in successive
pairing rounds. Assembly adds up to two internal nodes. Neither editor
prepares blocks on edits. At setup the indexed editor pays this build
for all rows, then keeps the header, concrete lines with comments, leaf
widths and internal summaries and links. Leaf events are empty. The
original keeps the lines as a list. Both keep revision, status and one
optional byte offset. No earlier snapshots are needed.

| Live read | Retained rows / tree nodes | Height | Indexed visits | Original ordinal visits + rebuilt lookup |
| --- | ---: | ---: | ---: | ---: |
| 64 uses | 64 / 127 | 7 | 7 | 64 + 7 |
| After accent | 64 / 127 | 8 | 8 | 64 + 7 |
| One large prepend to pair | 66 / 131 | 9 | 2 | 66 + 3 |
| 64 separate prepends to pair | 66 / 131 | 65 | 65 | 66 + 3 |
| Same after repacking | 66 / 131 | 8 | 3 | 66 + 3 |

Each original live read additionally prepares every row and builds a
fresh index. Each indexed live read prepares one row even on repeated
reads. A lost selection skips both. One paste and many prepends produce
equal sources and the same selection at 132, yet very different paths.
Repacking traverses all nodes, collects all 66 lines and builds a new
tree including width computations. `repack_eq` preserves the editor
projection. There is no automatic balancing. Logarithmic navigation
requires logarithmic height.

**A long endpoint can dominate.** Delete 1,028 bytes at offset 3 in
three uses with a 1,024-character ASCII comment. Both trials reparse
four bytes. Moving the comment from the second row to the first raises
endpoint rendering from 4 to 1,028 bytes. Adding an accent to that
first row renders 2,052 endpoint bytes and reparses 1,030 bytes versus
1,034 for full recognition. The saving depends on record sizes as well
as height. These are logical counts on this reader. They exclude the
instrumentation itself, allocator behavior, physical sharing, reclamation
and wall time.

## Replay

From the development shell run

```sh
lake build Examples.StyleReparseCases
lake env lean --stdin <<'LEAN'
import Examples.StyleReparseCases
open StyleRepair.TextEdit StyleRepair.TextEdit.Window
#eval [run [accent, middle], run retry, update large accent,
       update (update large accent) flipHeader].map fun s =>
  (s.revision, s.status, s.selected, focused s)
#eval work large accent
#eval work (update large accent) flipHeader
#eval work large eraseBody
#eval work (run []) paste
#eval work (run [accent]) middle
#eval work (run [accent]) bad
#eval work (big [useX, huge, useX]) (change 0 3 1028 "")
#eval work (big [huge, useX, useX]) (change 0 3 1028 "")
#eval [large, update large accent, run [paste], skew, repack skew].map readWork
#eval ((run [paste]).editor.source == skew.editor.source, (run [paste]).selected, skew.selected)
#eval work (big [huge, useX, useX]) accent
#eval work skew (change 64 132 0 "x")
LEAN
```
