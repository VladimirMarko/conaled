# Reconstruct only the surviving sides of an edit

The [local editor](local-joins.md) splits a measured tree twice to
replace bytes from i up to j. It uses the prefix from the first split
and the suffix from the second. On deletion almost all of the work
of restoring balance can go into discarded subtrees. Here a shared
descent skips those joins. It preserves the exact shape of both
retained trees, so even the next edit starts with the same tree.

## Which sides matter?

A [one-sided partition](../../Applications/Incremental/WeightSide.lean)
visits the same covering leaf as the full split. It returns that item,
the local offset and one tree. On ascent a prefix query reattaches
a left sibling only when it descended right. A suffix query reattaches
a right sibling only when it descended left. `sides` proves that the
two results at a single position have exactly the original subtrees,
item and offset. Their join calls and logical copies sum to the cost
of one full reconstruction. Two independent descents still visit the
path twice.

For [two ordered endpoints](../../Applications/Incremental/WeightRange.lean)
use `takeSpan` with a balanced tree and `i ≤ j < width`. The raw
traversal assumes this order. Follow the common path until the endpoints
separate or reach the same leaf. At a fork, descend into the left child
for the prefix and into the right child for the suffix. Neither child
needs to be attached to the other. Above that fork the same one-sided
rules reattach surviving siblings. `fused_eq` recovers the two independent
answers, including their ascent costs. `Span.visits` subtracts the
number of shared nodes once from the two path lengths.

Each common branch adds one shared visit. At divergence the fork itself
also counts. A shared leaf counts once even if its offsets differ.
For a tree of n rows and the [cubed-count rank](local-joins.md)
`R(n)`, `Across.cost` bounds visits by `2R(n)+1`, join calls by `6R(n)`
and new internal nodes by `18R(n)`. The full-split theorems supply the
last two bounds by projection. `coincident` gives equality with one
full split in all three counts at equal offsets. Equality of *items*
would not license the same shortcut. The tree may contain duplicates
and zero-width entries. Exact boundaries go right and a zero-width
entry never covers a byte. The timed example preserves an initial
zero-width signal and drops two identical zero-width signals strictly
between the two covering occurrences.

## Four editor plans

[The editor](../../Examples/StyleRange.lean) accepts byte ranges
`i ≤ j ≤ file size`, including insertions where i equals j. It checks
revision and size before descent. The two-byte header and EOF need
no covering row. When either endpoint lies outside the body, the
shared plan uses separate queries, descending only for body endpoints.

| Plan | Navigation | Reconstruction |
| --- | --- | --- |
| Full | Two independent cuts | Both sides at each cut |
| Equal | Reuse one cut if the offsets coincide | One full split on equality, otherwise two |
| Sides | Two independent cuts | Only the surviving side of each |
| Shared | Follow the common path once | Only the surviving side of each |

Both cuts expose the same record fragments as before, including the
line feed. The byte at j can start an existing row that must participate
in recognition. The plan cannot skip this row, even on an empty edit.
`parse_eq` gives the same packed file on success and the same failure
otherwise. `step_eq` gives equality of state transitions, including the
retained shape. `correct` transports the full raw editor contract for
arbitrary histories starting from recognized bytes. These include stale
revisions, UTF-8 interior cuts, malformed fragments and selection changes.

[Endpoint accounting](../../Examples/StyleRangeWork.lean) charges both
queries before any boundary or recognition failure. The plans perform
every retained join eagerly. There is no deferred reconstruction bill.
Stale and out-of-range requests cost zero endpoint work. `full_eq`
matches the original counters. `work_le` bounds every plan componentwise
by Full. `fewer` proves Shared visits strictly fewer nodes than Sides
when both endpoints are in the body. The bound concerns the two paths.
Checking two offsets at a common branch need not cost the same as
checking one offset.

## Replay results

Each triple gives descent visits, join calls and internal nodes created
by the endpoint queries. Each new internal node requires one summary
update. The first three runs have 64 requests each.

| Workload | Full | Equal | Sides | Shared |
| --- | ---: | ---: | ---: | ---: |
| Prepend | 782 / 774 / 646 | 391 / 387 / 323 | 782 / 387 / 323 | 391 / 387 / 323 |
| Alternate distant edits | 772 / 644 / 516 | 772 / 644 / 516 | 772 / 322 / 258 | 386 / 322 / 258 |
| Header | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 |
| Paste 64 rows | 4 / 2 / 0 | 2 / 1 / 0 | 4 / 1 / 0 | 2 / 1 / 0 |
| Delete through 64 rows | 14 / 12 / 10 | 14 / 12 / 10 | 14 / 0 / 0 | 13 / 0 / 0 |
| Two offsets on one row | 14 / 12 / 8 | 14 / 12 / 8 | 14 / 6 / 4 | 7 / 6 / 4 |
| Remove 16 bytes | 14 / 13 / 9 | 14 / 13 / 9 | 14 / 5 / 3 | 11 / 5 / 3 |
| Accent, malformed cut and stale retry | 8 / 4 / 0 | 4 / 2 / 0 | 8 / 2 / 0 | 4 / 2 / 0 |

The same-row trial replaces a one-byte opcode ending just before LF.
Equal does no better than Full. For the large deletion every reattachment
in the original splits was discarded. Shared still descends to both
leaves. For the malformed interior cut alone it visits two nodes and
makes one join call that returns an existing tree, with no allocation.

The second table adds all other internal nodes, including the fresh
fragment, final joins and any periodic rebuilding. The last two columns
give the period-eight policy's endpoint visits and additional gather
visits. The four local plans never gather survivors for rebuilding.

| Workload | Full nodes | Shared nodes | Period-eight nodes | Period-eight paths | Gather |
| --- | ---: | ---: | ---: | ---: | ---: |
| Prepend | 1,008 | 685 | 598 | 430 | 600 |
| Alternate distant edits | 836 | 578 | 840 | 528 | 1,016 |
| Header | 0 | 0 | 504 | 0 | 1,016 |
| Paste 64 rows | 70 | 70 | 65 | 4 | 0 |
| Delete through 64 rows | 10 | 0 | 10 | 14 | 1 |

On prepends, 64 fragment internals and 298 final join nodes remain.
On distant edits there are no fragment internals and the final joins
create 320 nodes. Sharing the two endpoints removes only part of the
work. A range replacement that carries the new fragment directly up
the path could change the shape, so its next-edit costs would need a
separate comparison.

These are logical counts. They exclude the initial load, new leaves,
parser and rendering work, role checks, physical allocation and wall
time. The [checked cases](../../Examples/StyleRangeCases.lean) run the
counter separately from the edit. The output lists Full, Equal, Sides
and Shared, then period-eight paths, copies, other internal nodes and
gather visits, then the previous local trial. Add the latter's
`internal` and `joins` to a plan's endpoint copies for total internal
nodes. The final samples check an EOF insertion and a header replacement
ending at the first body row.

```sh
lake build Examples.StyleRangeCases
lake env lean --stdin <<'LEAN'
import Examples.StyleRangeCases
open StyleRepair.TextEdit StyleRepair.TextEdit.Window
open StyleRepair.TextEdit.Window.Balance StyleRepair.TextEdit.Window.RangeEdit
#eval RangeEdit.compare pair 4 prepends
#eval RangeEdit.compare many 66 distant
#eval RangeEdit.compare many 128 headers
#eval RangeEdit.compare pair 4 [paste]
#eval RangeEdit.compare many 128 [eraseBody]
#eval RangeEdit.compare many 128 [middleRow]
#eval RangeEdit.compare many 128 [nearby]
#eval RangeEdit.compare pair 4 [accent,middle,replace]
#eval sample Local.beginPair appendUse
#eval sample Local.beginPair bindFalse
LEAN
```
