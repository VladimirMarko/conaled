# Find the next diagnostic without rendering the file

In the [linked editor](linked-repair.md), lengthening one comment can
shift every later diagnostic. A caller who asks for one warning can
avoid computing all those positions.

Take two regions with eight uppercase stamps each. Each region starts
with the one-byte header `-` and LF. Each stamp is `S` and LF.
The first warning is at byte 2, the second at 4 and the first in the
right region at 20. Add `é` to the first stamp's comment. The second
warning moves to 6 and the first on the right moves to 22.
The right tree stays untouched.

## What does a cursor select?

Use zero-based UTF-8 offsets in the current LF-terminated rendering.
Ask for the **first diagnostic whose start is at or after the cursor**.
No rounding is necessary. Bytes 3 and 4 are inside the encoding of `é`.
Both select the warning at 6. A cursor of 6 selects that same warning.
At 37 there is no later warning. Absence returns `none`.

Order comes from the independent list report, left region then right,
and source order within each region. The current compiler reports at
most one issue at a line start. It checks unbound names before old
spelling. The general search allows multiple events at one start and
zero-width items. Ties keep item order and then the supplied event order.

The answer identifies a position in a snapshot. In a
[checked example](../../Examples/StyleCursorCases.lean), prepending
`SB` to a file containing `SA` leaves the same warning at byte 2.
The original occurrence now starts at byte 5. The distinguishing
comments just make the move visible to a reader. Editing by the old
revision fails as stale. Following A across edits would instead need
a transported mark or a stable identity with a deletion policy.
[Occurrence tracking](../../Applications/Sequences/OccurrenceCursor.lean)
demonstrates that distinction for queues. This client preserves the
existing single-session revision and ordinal interface.

## Why one descent suffices

The [layout](../../Applications/Incremental/Cursor.lean) supplies each
item's width and ordered events at its start. Each subtree stores three
numbers. Count guides ordinal edits. Width shifts positions in the
following subtree. Reach is zero for no events or one plus the last
relative event position.

For a subtree starting at `n`, a qualifying event exists exactly when
reach is positive and `cursor < n + reach`. When joining two subtrees,
shift a nonzero right reach by the left width and take the maximum with
the left reach. Zero on the right must stay zero. Otherwise an empty
suffix could invent an event.

`Summary.hits_join` splits this existence test into the two local tests.
They determine the reach at base zero, which gives an extensional proof
of associativity. `Tree.Valid.ordered` uses the existing
[ordered summary](../../Applications/Sequences/OrderedSummary.lean)
append law. The independent `flat` function enumerates every event with
an explicit base offset. `Tree.Valid.correct` connects the cached test
to existence in this enumeration. If the left child qualifies, descend
left. Otherwise add the left width and descend right. At a leaf test
its start against the cursor and use the first event. `Tree.Valid.seek_eq`
proves the resulting answer equals a linear search in the enumeration.

A root summary alone loses information. Compare three lines `S s S` and
`s S S`, each letter on its own line. The code, width, number of warnings
and last warning agree. A query at zero returns 2 in the first case and
4 in the second. This separates these summaries from the full query
contract. It gives no general lower bound on space.

Timed labels exercise the same theorem. An interval of duration three
starts with labels A and B, then two units pass without a label, then
C occurs. Cursor zero chooses A. Cursor one chooses C at five.
No compiler, byte encoding or binding hypothesis enters the search law.

## Composition with repair

The [sequence operations](../../Applications/Incremental/CursorEdits.lean)
keep the cached measures valid and project to list lookup, replacement,
deletion and concatenation. The [session](../../Applications/Incremental/CursorSession.lean)
uses these operations to run the same prepared-item adapter as the
linked editor. Moving a use prepares it again under the destination
binding. Changing a comment preserves the existing block. Rebinding
prepares the whole selected region.

`session_history` proves that flattening after any finite sequence
of operations agrees with the earlier cached transitions, including
failed operations. The [style specialization](../../Examples/StyleCursor.lean)
uses the actual resolver and emitter. Its `issues` theorem recovers
the existing diagnostic list, accounting for both headers and the LF
after every record. Its `correct` theorem composes the search and history
results with the original [compiler agreement](../../Examples/StyleLinked.lean).
It compares revision, reply and selected issue with editing plain lines,
recompiling both regions and searching the complete report. None of the
flattening operations in this proof run during an ordinary query.

## Cost of a prepared editor

`query` tests the left region summary once and descends one region.
`query_bound` limits recursive visits to the larger tree height, counting
a leaf or empty root as one. Each branch reads the left summary and can
read its width again to advance right. The search returns zero or one
issue and computes no line widths. Even an empty result can descend the
rightmost path. These counts treat a natural number operation and a
summary read as one operation each. Space for offsets grows with the
size of the file.

| Request | Recursive edit visits | Join attempts | Widths | Prepared items |
|---|---:|---:|---:|---:|
| Add the accent to the first of sixteen stamps | 8 | 3 | 1 | 0 |
| Retry the stale move in the linked example | 0 | 0 | 0 | 0 |
| Reissue the move at revision one | 6 | 3 | 1 | 1 |
| Clear the binding for three entries | 5 | 2 | 3 | 3 |

Each request also compares the revision. Existing positions take one
descent to read and another to edit. Missing positions take one. Joins
read child summaries and prune empty children. Prepending adds one join.
Rebinding visits every node of the selected tree and joins at each
internal node. `work` models those branches separately. Its profiling
traversals are optional. Each width calculation renders the whole
changed line, including its comment. A prepared item costs one query
projection, resolution and emission under the existing adapter.

In the accent case each region has eight leaves and seven internal
nodes. Each leaf retains its source and compiled block, the width and
first optional issue. Each internal node retains two links and a
summary. The two roots, bindings, revision and reply complete the editor.
This describes one current version, with no retention of old versions
required. A search at 4 visits four nodes on the left and skips the
entire right tree. At 20 it visits four nodes on the right. Listing all
positions must emit sixteen issues. The original report also traverses
both regions, recomputes offsets and materializes the record and block
lists. It remains a better interface for callers needing all issues.

Initial construction joins adjacent pairs in rounds. The number of trees
halves, rounding up. This gives linear construction work plus preparation
and widths, and logarithmic height. Front insertion does no balancing.
Inserting eight records on an empty right side takes the last-warning
search from four visits in a fresh paired tree to eight. More prepends
can make both depth and stack use linear. Explicit `State.repack` walks
both trees once and pairs the retained entries again. It recomputes
widths and events but performs no resolution. In this case it restores
four visits. `repack_history` and `repack_eq` preserve session observations
and answers after arbitrary subsequent edits. No automatic scheduling
or amortized balance guarantee is assumed.

## Replay

In the [development shell](../../README.md#development-environment) run

```sh
lake build Examples.StyleCursorCases
lake env lean --stdin <<'LEAN'
import Examples.StyleCursorCases
open StyleRepair.Linked StyleRepair.Linked.Cursor
#eval profile (openFile dense) accent
#eval [4, 20, 37].map (query (replay dense [accent]))
#eval answer file [humanEdit, across 0, across 1] 10
#eval answer file [remove, missing, retry, clear] 13
#eval let s := replay (sheet [] []) (inserts 8)
      (query s 18, query s.repack 18)
LEAN
```
