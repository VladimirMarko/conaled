# Should an indexed neighbor list turn back into a list?

It can save service work on long runs of expensive traversals or cheap front
edits. Under the allowances below
the extra observation work makes the most informed rule more expensive
than a simpler observer on 15 of 18 runs. The three bridge tests at the switch boundary tie.
In particular the guarantee below does not justify installing the
rule on the rotating star of [the one-way trial](row-promotion.md).

## A decision that survives the next change

Start each directed adjacency row as a list with zero credit. Compare
tagged list and index service prices for the current event. Add the
positive part of the current price minus the alternative to the credit.
After serving that event, if credit has reached C = 12n+4 for n vertices,
convert to the other representation and reset to zero. Do this even
on the last event. Each conversion happens after the edit, so an edit
and subsequent retrieval may see different representations.

Use [the original row fees](graph-rows.md) with one extra unit on a
list edit to inspect its tag. Let d count entries skipped before a hit
or the whole list on a miss. On a traversal bill only the extra work
above a common scan.

| Event | List | Index | Skips needed while indexed |
| --- | ---: | ---: | ---: |
| Insert present | d+2 | 2 | 0 |
| Insert absent | d+2 | 10 | 8 |
| Delete present | 2d+2 | 10 | 4 |
| Delete absent | d+1 | 2 | 1 |
| Visit degree k | 1 | k+2 | measure k |

A list edit shares its depth and membership result with the edit
itself. An indexed edit knows membership. It can stop following links
as soon as the list would cost at least as much. The [checked caps](../../Applications/Incremental/Reach/RowSwitch.lean)
compute exactly the loss charged to the index. On a list visit the
loss is always zero. On an indexed visit the implementation collects
a temporary list and takes its length. There is no retained degree,
position map or forecast of future visits.

The representation invariant includes exact order and distinct
neighbors. Converting back follows the chain from its head and
recovers the original list. Both directions use the same update.
For a fixed start vertex, every history from distinct forward and
reverse rows gives the same ordered rows, discovery tree and reached
set as the linked implementation. This holds for arbitrary supplied
visit logs. The two visit lists are processed after discovery.
The trial supplies one entry per row traversed in each direction.
Repeated or missing hints can still preserve the answer but would
change the stream being priced. Each row is visited at most once
per discovery in its direction here. Thus postponing the switches
from those visits until discovery finishes is harmless.

## Bound the work above the cheaper service

Take out the smaller service price on each event. The remaining work
is service loss plus conversions. Charge C in both directions for now.
An offline schedule may pay C even before the first event to start
indexed. It can switch after any event. The [two-column calculation](../../Applications/Incremental/Reach/SwitchCost.lean)
works from the end of the stream. For each mode, add its loss to the
minimum of the same continuation and C plus the other continuation.
Take the cheaper initial choice, charging for an initial index.
This is the comparison even for the empty stream.

The online loss plus conversions is at most **five times** this
minimum. For accumulated credit e below C use potential 4e when
the modes agree and 3C−e when they differ. On a service with loss
r the offline mode either pays r too or there is a drop
of potential by r while the modes differ. If a conversion triggers,
e+r ≥ C. From equal modes, online cost plus change of potential
is r+C+3C−4e ≤ 5r. From different modes it is r+C−3C+e ≤ 0
because r ≤ C and e < C. An offline switch can increase potential
by at most 3C. The initial potential is zero or covered by the first
offline purchase. The final potential is nonnegative. The Lean proof
applies this to arbitrary duplicate-free row histories. The graph
comparison sums over independent schedules for all 2n rows.

For a second comparison charge 3n+4+9k for converting a degree k list
and 2+2k to read the head, traverse links and build a list from an
index. Both are at most C. On any offline schedule starting with
a list the number of sales is at most the number of purchases.
Every purchase costs at least C/4. So the flat conversion cost
of that schedule is at most eight times its variable conversion
cost. Applying this to a variable optimum gives the looser factor
40. This last comparison is arithmetic on the tariff. The driver
also checks these inequalities row by row and computes the variable
minimum by propagating the two best costs forward.

## Paying the observer

In addition to the common graph work, service and degree-dependent
conversions, charge four per row for setup as in the earlier trial.

* On a list edit allow fourteen plus three per skipped entry.
  Use the earlier three for extending the depth and testing results
  on return. Allow two counter accesses, two result tests, two
  membership and operation tests, four price operations, a loss
  subtraction, credit addition, threshold comparison and a reset.
* On an indexed edit allow fourteen for the same bookkeeping
  including a second membership read alongside the update and choosing
  the cap. When the cap is positive add two for
  starting and stopping and four per probe up to the cap, including
  the final hit or miss test. Allow a fuel test, head inspection,
  equality and link read. The blind policy instead keeps the credit
  unchanged for two accesses and charges no probe. It observes all
  visits and list edits normally.
* Allow twelve per visit for logging a row when traversed, replaying
  its identifier, accessing and rewriting both fields, testing the
  tag and updating the credit. On an indexed visit add four plus
  three per neighbor for collecting and measuring the temporary list.
  The workload reconstructs logs from a reference execution outside
  these charges, using the detached vertices for incoming rows and
  new arrivals for outgoing rows. Pricing assumes the traversal can
  emit these identifiers directly.

These are logical work units with unit vector operations. The bound
excludes observer charges. Relative to the variable optimum, excess
above the common and minimum service work is at most 40 times its
loss and conversions **plus** the observation bill. Keep one credit
below C per row besides the [existing storage](row-promotion.md#prices).
Allow up to n visit identifiers per direction in this trial and up
to n temporary list cells per indexed visit. Conversion may keep
both structures live. Retained roots can pin all previous structures.
No runtime, physical allocation or space bound on retained histories
follows from the loss comparison.

## Replay and a failure of partial observation

Run the [workloads](../../Examples/TurnWork.lean).

```sh
direnv exec . lake build Examples.TurnWork
printf 'import Examples.TurnWork\n#eval Examples.TurnWork.display\n' | direnv exec . lake env lean --stdin
```

The first twelve streams are shared with the earlier trial. The
first vector gives assignments, common work including cheaper service,
flat optimum and variable optimum above it. The other two vectors
give switch count, loss, degree-priced conversions, observation
including setup and grand total, first for the capped observer then
for the blind observer. All runs have 32 vertices, so C is 388.

```text
core [29, 39251, 1908, 1899] [1, 1930, 289, 5439, 46909] [1, 1930, 289, 4881, 46351]
short [62, 7923, 388, 379] [1, 422, 370, 5060, 13775] [1, 422, 370, 3114, 11829]
rotate [496, 51323, 388, 379] [1, 422, 370, 33704, 85819] [1, 422, 370, 15266, 67381]
front [496, 49339, 2364, 2346] [7, 3016, 1702, 33634, 87691] [1, 2236, 379, 16196, 68150]
reversed [496, 50331, 1380, 1371] [4, 1822, 873, 33628, 86654] [1, 1414, 370, 15266, 67381]
long [1488, 150523, 388, 379] [1, 422, 370, 99176, 250491] [1, 422, 370, 43042, 194357]
incoming [496, 41217, 388, 379] [1, 422, 370, 27752, 69761] [1, 422, 370, 9314, 51323]
occupied [496, 38427, 388, 379] [1, 399, 379, 15341, 54546] [1, 399, 379, 9617, 48822]
promote [21, 3277, 388, 379] [1, 390, 379, 2014, 6060] [1, 390, 379, 1918, 5964]
switch [533, 41165, 388, 379] [1, 390, 379, 16350, 58284] [1, 390, 379, 10110, 52044]
hot [360, 28333, 388, 370] [1, 390, 370, 11506, 40599] [1, 390, 370, 7426, 36519]
reads [856, 393885, 776, 432] [2, 793, 432, 211128, 606238] [2, 793, 432, 207048, 602158]
drain [52, 6253, 630, 443] [1, 638, 379, 3440, 10710] [1, 638, 379, 2786, 10056]
thin [1068, 103789, 630, 443] [2, 782, 397, 56736, 161704] [1, 4670, 379, 31234, 140072]
empty [1076, 79981, 630, 443] [2, 778, 381, 32952, 114092] [1, 1662, 379, 19170, 101192]
below [39, 21817, 377, 377] [0, 377, 0, 12151, 34345] [0, 377, 0, 12151, 34345]
above [40, 21891, 406, 406] [2, 809, 432, 13488, 36620] [2, 809, 432, 13488, 36620]
repeat [480, 244069, 4872, 4865] [24, 9708, 5184, 159040, 418001] [24, 9708, 5184, 159040, 418001]
```

On rotate the earlier one-way rule costs 59,062. Here one switch
still suffices, but tracking alone costs 33,704 with probes and
15,266 without. On reads, both observers discard the index during
the bridge cycles. They both spend more on observing traversal
than the one-way rule spent on the extra work of retaining its index.

Drain appends deletions in head order to promote. Empty then attempts
1,024 more deletions of an absent edge. The blind observer never
reverses the first promotion. This one empty row loses one unit on
every future request while a list pays no loss. The other direction
is already a list. Always keeping lists costs
only a fixed amount above minimum service for any such extension.
Thus there is no finite competitive factor for blind loss and
conversions. An empty check alone also misses thin. Stop draining
after 23 removals, leaving eight neighbors. Insert edge 0→9 and
delete it again 512 times. Insertion ties and a deletion at the
front loses eight on the indexed outgoing row. Blind loss rises
to 4,670 against 782 with probes, yet the blind observer still
wins in total charges.

Below starts with the bridge to vertex one and its fan of 30.
Thirteen inserts of the deepest existing neighbor lose 13×29 = 377,
then thirteen bridge cycles leave that fan a list. Above adds one
such insert before the cycles. Now 406 triggers conversion and
thirteen visits at 31 each trigger reversal. Repeat does this twelve
times. Even knowing the exact loss can induce 24 switches, while the
offline schedule can keep lists throughout for 4,872 loss at most.
The variable optimum saves just seven more.
