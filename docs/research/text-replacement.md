# Which use survived the text edit?

Open the following UTF-8 file. Each record ends with LF. The `-` header
leaves `x` unbound. Select the second use at byte 4, counting from zero.

```text
-
x
x
```

Insert `x` and LF at byte 4. The original use now starts at byte 6.
Insert those same bytes at byte 6 instead and the original stays at 4.
Both results contain three identical uses. Both have the same parse,
revision, status and warnings at bytes 2, 4 and 6. After the first edit,
a tool that kept showing the warning at 4 would silently switch targets.

[`no_inference`](../../Examples/StyleTextEditCases.lean) proves that no
function of those observations always recovers the current address,
even with this fixed initial source and selection. An editor that
receives only the new parse must retire the ambiguous selection or ask
which use the author wants.

## A policy for byte replacements

The [linked editor](selection.md) receives explicit occurrence operations.
Here an accepted replacement identifies an old half-open interval
`[start, start + count)` and a sequence of fresh bytes.
Choose the one-byte opcode at the start of a parsed row as the tracked
occurrence. Its comment can change. Its binding and diagnostics can
change too. To keep offering the selection, require both conditions
at **every accepted edit**.

1. The original opcode byte survives. An address before the interval
   stays fixed. An address in the interval retires. An address at or
   after its end shifts by the replacement length minus the deleted
   length. For a zero-length insertion at the selected byte, the old
   opcode moves past the new bytes.
2. The resulting byte still starts a parsed row. Joining the two
   `x` rows by removing the intervening LF makes the second opcode
   part of the first comment. It loses its role. Splitting the rows
   again restores the text but the second selection remains absent.
   The first opcode survives both changes.

Replacing an opcode with an identical copy retires it. A deletion
followed by a paste has the same limitation. To preserve identity on a
move the client needs explicit evidence, for example an accepted move
in the linked editor. A guessed match between equal rows is insufficient.

## Recognition and rejection

[The reader](../../Examples/StyleBytes.lean) accepts a single region.
Its one-byte header is `-`, `0` or `1`. Subsequent rows use the existing
[stamp parser](../../Examples/StyleEditor.lean). The first character is
an opcode, the rest a comment. LF separates records. Decoding uses
`String.fromUTF8?`. A final equality check requires complete re-encoding
to the input bytes, so an unterminated final row cannot be dropped.
For the report comparison, a fixed empty second region follows the
source. It contributes no diagnostic and shifts no first-region byte.

Only start an editor from a successful recognition. Initial positions
outside the parsed instruction starts yield no selection. A stale revision
is rejected before processing bytes. Require an in-bounds interval,
decodable prefix and suffix, decodable insertion and successful recognition
of the new file. The cut checks reject even an identical byte replacement
that splits a character. Rejection retains the source, revision and mark.
An accepted request advances the revision once, even for equal text.

| Request on the initial example | Reply | Revision | Selected byte | Result |
| --- | --- | ---: | ---: | --- |
| Insert é in the first comment | accepted | 1 | 6 | unbound |
| Replace only its first byte with itself | malformed | 1 | 6 | unbound |
| Replace the second opcode with ? | malformed | 1 | 6 | unbound |
| Replace both bytes of é with a dot | accepted | 2 | 5 | unbound |
| Reuse the revision-zero request | stale | 2 | 5 | unbound |
| Replace the header with 1 | accepted | 3 | 5 | literal true, no issue |

A second correction replaces the invalid question mark proposal with
a valid uppercase `S` at the same revision and range. The compiler
reports a spelling warning at byte 6. The original selection is gone.

## Why the mark can be trusted

[The splice laws](../../Applications/Incremental/Splice.lean) compare
address arithmetic to a vector with one bit for each original byte.
Splice that vector just like the text, inserting only false bits.
Then clear any remaining mark outside the allowed positions.
`Tracks.move` and `Tracks.prune` preserve pointwise agreement.
`Tracks.scan` recovers exactly the current selection. `Edit.survives`
shows that a transported address avoids the inserted interval and
retains its element.

[The editor](../../Examples/StyleTextEdit.lean) re-encodes its parsed
source and uses array slices. The reference keeps raw bytes and uses
list take and drop. Both use the same grammar, cut checks and definition
of an opcode position. `ordinal_eq` and `ordinal_start` characterize
that position by the byte extent of the preceding rows in both
directions. `encode_recognize` recovers the exact accepted bytes.

Starting from `initial`, `Matches.history` covers every finite request
stream. Status and revision agree. The editor holds the parse of the
reference bytes and the selection is exactly the scanned mark. The
editor asks the measured tree about one row. The reference reparses
and filters the complete rebuilt compiler diagnostics at the surviving
byte. `Matches.answer_eq` proves agreement and `Matches.available`
shows that absence of a row coincides with absence of a selection.
`selected_iff` gives the exact two-condition rule above on accepted
edits. `original_byte` preserves the byte value along any surviving path.
`lost` prevents resurrection. Equal value by itself would permit the
silent target switch at byte 4.

## Cost and use

The online state stores the current parse, revision, status and one
optional byte offset. It retains no edit log. The raw reference keeps
the current byte sequence and an equal-length vector of Boolean marks.
A patch supplies two range numbers, a revision and the replacement
bytes. These counts describe logical storage. Natural numbers can grow,
and a list of Booleans need not be bit-packed.

For a mark in the suffix, transport traverses the inserted list to
obtain its length. Once the length is known, the address calculation
takes a bounded number of integer operations.
The editor still renders the source, checks cuts, constructs a new
byte array and recognizes the full result. These passes can visit
the whole input. The reference also splices, masks and scans the marks.
Neither route implements incremental parsing. For a surviving position
the editor checks the role by scanning rows from the front and repeats
that search on a read. `probe_eq` counts one visit per row through
the matching row, or every row on a miss. Computing widths can also
traverse comment text. Reading builds the index for the current
document, prepares the rows and descends one tree path.

Prepend sixteen uses to the example. The original selection is now at
byte 36 of 38. The reference carries 38 marks. Finding ordinal 17
takes 18 row visits. The subsequent tree lookup takes three visits.
These are separate costs. A future reader that already indexes source
spans could avoid repeating some of this work.

For #481 and #900 the useful boundary is a single ordered stream of
revision-checked spans plus evidence of the role after recognition.
A reader with multi-byte tokens, recovery from invalid intermediate
syntax or implicit binders would need its own survival rule. This
experiment leaves those readers unchanged and assumes neither
collaborative ordering nor durable identities.

## Replay

From the repository development shell run

```sh
lake build Examples.StyleTextEditCases
lake env lean --stdin <<'LEAN'
import Examples.StyleTextEditCases
open StyleRepair StyleRepair.TextEdit StyleRepair.Linked.Cursor
#eval (List.range 7).map fun i =>
  let s := watch (retry.take i)
  (s.revision, s.status, s.selected, (answer s).map fun x => (x.row.block,x.issues))
#eval (List.map (fun ps => (watch ps).selected)
  [[duplicate], [appendUse], [replace], [joinRows, splitRows]])
#eval let s := watch [longEdit]
      (s.selected, (oracle [longEdit]).marks.length, probe 36 2 s.source.rows,
       (inspectRow (openFile s.source.doc) (.left,17)).visits)
LEAN
```

The first trace ends at byte 5 with a true literal and no warnings.
The four selections are 6, 4, absent and absent. The last line gives
the long insertion's offset, mark count, ordinal search and tree visits.
