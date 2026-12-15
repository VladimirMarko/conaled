# When should a matching trace be restored?

If the only consumer asks for matching counts and positivity, keep the
counts. For a key with counts a and b, multiplication is cheap enough
to recompute the old and new contributions on demand. A selector can
find a cheaper branch yet spend more than it saves. With a consumer
asking for all traces at the end, a different problem remains.

## The choice

Keep the [matching-pairs contract](matching-pairs.md). Count every
matching pair of occurrences in the two initial bags. Apply each signed
batch atomically. Return acceptance, total, signed change and positivity
immediately. Rejection and empty grouped support leave the mode
unchanged. A zero change in the total alone says less. Moving a left
occurrence from key 0 to key 1 can preserve the total while changing
both rows, as in `zero_change`. Let n count keys and k count keys with
nonzero net count changes in an accepted batch. For k positive compare
three moves.

| Move | From warm | From cold | Next |
|---|---:|---:|---|
| Keep | 10k | 12n + 1 | Warm |
| Scan | 3n + 1 | 3n | Cold |
| Update counts directly | 4k + 1 | 4k | Cold |

The small menu admits keep and scan. The extended menu adds direct.
Both use [shared-count reconstruction](scan-choice.md) for warm keep.
These prices cover the branch and a unit tag write on change. A cold
row stores a pointer slot beside its current counts. Unchanged rows can
hold obsolete traces. A touched cold row gets the shared dummy. Scan
reads only counts and computes the sum. Direct recomputes two products,
subtracts and adds to the total. Keeping a warm trace rebuilds the row
from the new counts and subtracts the old root value. Keeping from cold
first installs counts, then maps all rows, then sums the new roots.
Charge two for read and write, three expression visits, three trace
nodes, one product and one mask union, then a read and addition per row.
This second pass explains the extra n against the previous 11n model.

Traces requested at termination must be ready in the index. From warm
this is free. From cold map the rows once to reconstruct the traces.
No counts changed, so retain the current total and downstream copy.
There is no summation pass or total store. Pay 10n + 1 for the rows
and the tag, or 641 at 64 keys.
This makes the index available to a subsequent consumer. Sending every
node to an external client would add serialization to every strategy.

## Why mode changes are safe

[The device](../../Applications/Incremental/Matching/Delay.lean)
always stores exact counts, total, a clean grouping scratch vector
and the downstream copy. Warm adds the full canonical row law.
The warm branch is the only one that needs the previous payload.
A cold scan, direct update and rebuild use just the unconditional part.
The rebuild establishes the stronger law before any use of new roots.
`history_ok` works after arbitrary previous selectors, including
switches in both directions. `delivered` reestablishes the warm
contract at termination. In the two-key control, a scan changes counts
at key 1. A keep at key 0 must also rebuild key 1. Its contribution
is then four and the next change there brings the total from six to
eight.

Cold still reserves n slots. There can be up to three old trace nodes
per untouched key. Data for old versions can stay live too. Releasing
trace storage is a different action. With these paired rows, packing
counts into a fresh flat vector would require at least n row reads and
n writes, plus scratch and any eventual reconstruction. Dropping the
last reference to a separate trace vector could instead be constant
logical work, with other row accesses priced for that representation.
Neither operation is included in a one-unit tag change.

## Which choices depend on the future?

[Start at the end](../../Applications/Incremental/Matching/DelayPrice.lean).
Use the terminal charges for the two modes. At each positive k minimize
current price plus the continuation charge at the next mode. The two
cold moves share a continuation. `optimal` gives an attaining schedule
and a lower bound over the allowed moves. [Connect the prices to raw
batches](../../Applications/Incremental/Matching/DelaySchedule.lean)
using exact counts and clean scratch. They determine the acceptance
test and grouped widths independently of the selected moves.
`realized` expands a schedule back to the original commands. Even
batches skipped by the schedule produce outputs. `least_paid`
transfers the minimum to these executions. This benchmark knows the
future and pays no search charge. Its dynamic program is a reference
calculation outside the online bill.

For n = 64 starting warm without a final request, width 15 now
costs 150 to keep. The old dilemma at 15 disappears. Width 20
restores it in the small menu. Before a full batch, scan twice for
385. Before a singleton, keep twice for 210. Neither first move is
optimal for both. Starting cold, the cheapest immediate move always
scans. On r+1 singletons this costs 192(r+1). Rebuilding immediately
then keeping costs 769 + 10r. This is a gap in branch charges. The
shared validation and delivery costs remain positive.

In the extended menu without final demand, take the cheaper of 4k
and 3n, switching from warm at most once. The first positive k more
than repays that switch compared with keeping. `optimal_bounded`
proves the actual online selector attains the offline minimum in this
case. With a required final trace, start warm at width one. Stopping
there favors keep at 10. With three dense batches to come, direct
then two scans and a keep on the last batch wins at 1,158.
Scanning the last batch and restoring afterwards costs 1,222 in all. Even this menu then
requires foresight for exact optimality.

## Paying for the decision

Use the logical units from [the scan comparison](scan-choice.md#replay-and-cost-comparison).
Vector probes, arithmetic and tests take constant work. Field selection,
loop control and pointer traffic are free. Charge the shared dispatch on
acceptance and empty support as before. Read the mode as a tag for
dispatch. Charge its storage on change. The initial mode is supplied.
The fixed three-node program, including lowering, is available before
setup. For initial lengths l and u the base is

```text
13n + 7(l+u) + 2l + 5 + (7n if warm)
+ 9R + G + 6C + 5K + 9B.
```

The first line includes counting, scratch, building rows, summing,
initial downstream state and delivery. Warm adds the trace construction.
The second covers R raw records, G emitted groups, C checks up to and
including any failure, K installations and B complete responses. It
includes the one subtraction and the downstream update on each batch.
Rejected and empty batches still pay these charges as applicable.

Add branch and terminal prices, then any selector work. Fixed moves
have none. Both immediate selectors charge 2k visits and increments
on each positive accepted width, two multiplications, comparison and
dispatch. In the small menu add one for the switch adjustment. These
are allowances even when the cold flag lets the selector short-circuit.
For the extended menu, a bounded test instead pays two setup operations
for t = floor(3n/4), then 2 min(k,t) + 3 for traversal and decrements,
stopping, emptiness and dispatch.

**The bounded selector always loses to fixed direct** under these prices.
Both end each active batch cold, hence pay identical switches and terminal
restoration. For k ≤ t both update counts. For larger k scanning saves
4k − 3n ≤ n. The test has already traversed t cells and costs more than
n. `cheaper_fixed` gives strict inequality even on an empty history
because of setup. A supplied constant-time support size would change
this conclusion. At 64 keys an all-key update saves 64 branch units,
enough to cover a few comparisons. Grouping here produces a list with
no stored length. Counting it during drain would also need pricing.

## Replay

Build [the driver](../../Examples/DelayWork.lean) with
`direnv exec . lake build Examples.DelayWork` and run

```sh
printf 'import Examples.DelayWork\n#eval Examples.DelayWork.display\n' | direnv exec . lake env lean --stdin
```

The Boolean is the initial warm flag. Each line gives

1. Base, small selector, extended selector and bounded selector charges.
2. Offline branch minima for the small then extended menu, each first
   without then with terminal demand.
3. Three pairs in the same demand order for fixed keep, scan and direct.
4. Two lists for small and extended immediate choices. Each starts with
   the same two demand columns, then mode changes and cold-to-warm moves
   before any final request. The bounded test makes the same extended
   choices. Only the selector cost differs.

The reference enumerates pairs after raw edits. The driver checks all
four fields, counts, warm contributions and final readiness. It compares
installed support to keys changed by the reference and checks the bounded
selector's branch bill independently. Inspection, reference execution,
offline scheduling and printing are outside the tariff.

```text
transfer false [135, 16, 14, 12] [12, 31, 10, 31] [35, 35] [12, 33] [12, 33] [12, 33, 0, 0] [10, 31, 0, 0]
transfer true [149, 16, 14, 12] [13, 30, 11, 30] [30, 30] [13, 34] [13, 34] [13, 34, 1, 0] [11, 32, 1, 0]
empty false [898, 0, 0, 2] [0, 641, 0, 641] [0, 641] [0, 641] [0, 641] [0, 641, 0, 0] [0, 641, 0, 0]
empty true [1346, 0, 0, 2] [0, 0, 0, 0] [0, 0] [0, 0] [0, 0] [0, 0, 0, 0] [0, 0, 0, 0]
mixed false [3634, 273, 270, 205] [576, 971, 388, 971] [1419, 1419] [576, 1217] [516, 1157] [576, 1217, 0, 0] [388, 1029, 0, 0]
mixed true [4082, 273, 270, 205] [577, 972, 389, 972] [1290, 1290] [577, 1218] [517, 1158] [577, 1218, 1, 0] [389, 1030, 1, 0]
old false [2514, 168, 166, 134] [384, 961, 252, 829] [1409, 1409] [384, 1025] [316, 957] [384, 1025, 0, 0] [252, 893, 0, 0]
old true [2962, 168, 166, 134] [343, 790, 253, 790] [790, 790] [385, 1026] [317, 958] [343, 984, 1, 0] [253, 894, 1, 0]
fork false [2619, 178, 176, 144] [384, 961, 272, 849] [1409, 1409] [384, 1025] [336, 977] [384, 1025, 0, 0] [272, 913, 0, 0]
fork true [3067, 178, 176, 144] [385, 840, 273, 840] [840, 840] [385, 1026] [337, 978] [385, 1026, 1, 0] [273, 914, 1, 0]
stay false [1296, 52, 50, 50] [384, 779, 84, 725] [779, 779] [384, 1025] [84, 725] [384, 1025, 0, 0] [84, 725, 0, 0]
stay true [1744, 52, 50, 50] [210, 210, 85, 210] [210, 210] [385, 1026] [85, 726] [385, 1026, 1, 0] [85, 726, 1, 0]
five false [987, 35, 30, 27] [809, 809, 20, 661] [809, 809] [960, 1601] [20, 661] [960, 1601, 0, 0] [20, 661, 0, 0]
five true [1435, 35, 30, 27] [50, 50, 21, 50] [50, 50] [961, 1602] [21, 662] [50, 50, 0, 0] [21, 662, 1, 0]
sparse false [1797, 224, 192, 162] [1079, 1079, 128, 769] [1079, 1079] [6144, 6785] [128, 769] [6144, 6785, 0, 0] [128, 769, 0, 0]
sparse true [2245, 224, 192, 162] [320, 320, 129, 320] [320, 320] [6145, 6786] [129, 770] [320, 320, 0, 0] [129, 770, 1, 0]
final false [4926, 406, 402, 304] [768, 1345, 580, 1157] [2689, 2689] [768, 1409] [772, 1413] [768, 1409, 0, 0] [580, 1221, 0, 0]
final true [5374, 406, 402, 304] [587, 1164, 581, 1158] [1930, 1930] [769, 1410] [773, 1414] [587, 1228, 1, 0] [581, 1222, 1, 0]
bursts false [7689, 868, 816, 638] [3352, 3799, 960, 1537] [3799, 3799] [9984, 10625] [1216, 1857] [9984, 10625, 0, 0] [960, 1601, 0, 0]
bursts true [8137, 868, 816, 638] [2593, 3040, 961, 1538] [3040, 3040] [9985, 10626] [1217, 1858] [7801, 8442, 1, 0] [961, 1602, 1, 0]
dense false [44133, 4256, 4224, 3170] [6144, 6721, 6144, 6721] [20609, 20609] [6144, 6785] [8192, 8833] [6144, 6785, 0, 0] [6144, 6785, 0, 0]
dense true [44581, 4256, 4224, 3170] [6145, 6722, 6145, 6722] [20480, 20480] [6145, 6786] [8193, 8834] [6145, 6786, 1, 0] [6145, 6786, 1, 0]
```

Transfer starts with left [0], right [0,1], moves the left occurrence
to 1 then removes it. Other rows use 64 empty keys. An insertion of
width k adds one on each side at the first k keys. Empty attempts an
invalid deletion, submits an empty list and cancels a singleton in one
batch. Mixed inserts a dense batch after the rejection and undoes it
after the empty and cancellation cases, then adds a singleton. Old,
fork and stay use widths [15,64], [20,64] and [20,1]. Five repeats a
singleton insertion. Final uses [1,64,64,64]. Sparse and dense alternate
insertion and deletion for 32 commands. Bursts inserts 12 singletons,
adds all keys, then undoes both groups in order and repeats the block.

For cold bursts without final demand, add 7,689 to each strategy.
Keeping costs another 3,799, scanning 9,984 and direct 1,216.
The extended selector reaches 960 before paying 816 to select,
or 638 with the bounded test. Even the latter costs 382 more than
direct. With warm initial rows and final demand, five singleton
insertions cost 50 beyond the base for fixed keep. Direct pays
662 including restoration. The consumer's contract can justify
keeping traces even when selection alone cannot.
