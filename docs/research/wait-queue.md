# Wait for repeated queue work before switching

In the [first switch](switch-queue.md), one surprising notification
moves all later work to a map. Instead let the ordered rear finish
each insertion. Spend one plus the number of ranks compared inside
a slow insertion, and zero on the fast path. Convert immediately
after running out of credit. A duplicate deep in the front can
spend a large budget in a single call. The queue update returns this
charge during insertion. For a strictly increasing front of N ≥ 2
entries with an empty rear and the last key as cap, each repetition
of that key spends N+1. The checked `exhausted` example starts
with credit m(N+1) for positive m. After m copies it has converted
with the original front intact and an empty map.

The [queue](../../Applications/Parallel/PrefixBudget.lean) has two
clocks. Spending one per notification instead gives a prescribed
cut after any positive number of calls. Zero starts directly with
a cached minimum. For either clock the count is irrelevant to
the simulation. In rear mode forgetting the bill gives exactly
the old insertion, and conversion preserves the sorted view.
In map mode the existing cache law suffices. Thus removal and
ordered notification preserve the relation. For any strictly
increasing start and fuel the scheduler returns the ordinary store and ordered
gate and change flags, even for a reader unrelated to a graph.

## Charge the decision

Keep [the map charges](switch-queue.md#charge-the-guess).
The table isolates queue work. Graph extraction, the initial
union, user reads, visits and updates are common at fixed input.
Each integer, three-way rank comparison, clock update or pointer
occupies one logical unit as applicable. There is no timing claim.

* Start at two for an empty map and cache on a supplied front,
  or one plus front length for the rear and cap. Include a mode
  test on every notification and removal.
* A rear notification also pays for a saturating subtraction and
  zero test, a head shape test, a comparison if present and a cap
  comparison if reached. A fast insertion pays one new cell unless
  it sees a matching head. A slow insertion pays three fixed units
  for testing rear shape, a possible final cell and initializing
  the fallback charge. Allow three per visited rank for comparison,
  prefix reconstruction and counting. Apply the same allowance
  with both clocks.
* Whenever the rear must be flattened, pay two per rear and front
  cell if the rear is nonempty. This applies both on fallback and
  on conversion, which also pays three to inspect the rear and
  initialize map and cache. A rear removal pays a shape test and
  two per reversed cell when the front is empty.
* In map mode pay two head tests per notification, then two cache
  tests and four per insertion path position unless the head matched.
  Removal pays a shape test, a comparison if both minima exist,
  and a refresh test on success. When the cached minimum goes,
  charge four per erasure path position and one per position down
  the left spine of the new map. Include the terminal empty pop.

Beyond the previous representation keep one counter per saved
queue version, bounded by the original credit. The clock is a
fixed policy. The fallback count is temporary, at most the length
of the materialized list plus one. Rear cells occupy one slot per
key and map mode at most two, counting front and map separately.
A retained earlier version may pin old cells and paths through
conversion. Each independent branch can spend the saved credit
and pay for conversion again.

## Why a known notification count does not settle the choice

Consider a deterministic reader that sees each notification in order,
starts with the delayed rear or the cached map, and can convert once
to the map after any notification. It knows the initial sorted list,
the total number of notifications and that the batch will be drained
after the last one. It sees no later ranks. The comparison is with
the cheapest fixed cut on that same batch. Even with this horizon
there is no uniform constant factor under the queue tariff.

Choose k ≥ 2 and N = 2·4^(k²). Start with [1,…,N] and send N
notifications. The first k are copies of N. The two completions
share that prefix.

* Still on the rear after k? Continue with copies of N. Each
  of the first k insertions compared all N entries, as checked
  in `deep`. The rear has no buffered suffix and the head is 1,
  so each call really takes that fallback. Immediate caching
  instead holds just N in the map, coalesces it when the front
  reaches N and spends O(N) in total.
* Already converted? Finish with N+1 through 2N−k. The logical
  queue at the fork still holds [1,…,N]. All N−k new ranks
  enter the map. By `cliff`, refreshing its minimum during
  the drain alone visits at least k²·(N−k−4^(k²)) positions.
  Never converting costs O(kN), including the k long walks,
  constant work on each fresh append, a single reversal, all
  removals and the terminal test.

Both ratios grow at least linearly in k, since N/2−k ≥ N/4.
The same histories work without horizon information. The proof
uses unrestricted queue notifications. The graph tests below
exercise actual user lists separately. A ranked graph with a
prescribed fanout and no repeated edges might allow a better
guarantee.

The lower bound uses the tree in the executable map. At a balanced
node with left size L the whole size is at most 4L+3, including
the small-tree exception. Thus a left spine of d positions can
hold fewer than 4^d entries. Popping a rank removes at most one
entry from the map. Every decrease refreshes the minimum. Count
just the decreases that leave at least 4^(k²) entries, even when
the removed minimum was also at the head of the front list.

## Replay

The [driver](../../Examples/WaitWork.lean) feeds a batch and
attempts one removal per step, then drains completely. For graph
runs it starts with an empty batch and uses the actual notifications
from each preceding visit. It checks the gate order and the final
absence of notifications. Every policy must reproduce the same
removed ranks. On M notifications the offline comparison replays
M+2 cuts, including immediate caching and never converting. Ties
favor never, then the earliest cut. Only the chosen queue operations
are priced. The diagnostic driver retains the history, compares
removal lists and runs both endpoints as controls. Its instrumentation
repeats the rear insertion to recover its charge, walks the trees
to price paths and measures lengths to track peak entries. The
online policy reads the charge directly from the insertion result.

| History | Never | Immediate | Best cut | Best | 1 | 16 | 64 | 128 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Increasing | 643 | 3588 | never | 643 | 643 | 643 | 643 | 643 |
| Early duplicate | 741 | 3723 | never | 741 | 3628 | 741 | 741 | 741 |
| Last inversion | 858 | 3710 | 65 | 803 | 927 | 927 | 927 | 858 |
| Alternating extremes | 3959 | 3793 | 31 | 2836 | 3668 | 3522 | 3186 | 2980 |
| Decreasing | 522 | 3602 | never | 522 | 3558 | 522 | 522 | 522 |
| Delayed duplicates | 13506 | 5700 | 63 | 1355 | 1546 | 1546 | 1546 | 1738 |
| Shallow duplicates | 1379 | 4171 | never | 1379 | 4243 | 4273 | 4369 | 1379 |
| Interleaved | 1167 | 3771 | 64 | 840 | 1117 | 1117 | 1232 | 1167 |
| Keep duplicating | 13059 | 841 | 0 | 841 | 1099 | 1099 | 1099 | 1291 |
| Fresh suffix | 1469 | 3745 | never | 1469 | 4003 | 4003 | 4003 | 4195 |
| Graph increasing | 898 | 3843 | never | 898 | 898 | 898 | 898 | 898 |
| Graph reversed | 7065 | 3857 | 0 | 3857 | 4185 | 4185 | 4185 | 4561 |
| Graph alternating | 9949 | 4048 | 0 | 4048 | 4289 | 4289 | 4289 | 4446 |
| Graph last inversion | 1087 | 3843 | 63 | 1037 | 1154 | 1154 | 1154 | 1087 |
| Cancellation | 195 | 196 | never | 195 | 195 | 195 | 195 | 195 |
| Overlap | 57 | 64 | never | 57 | 64 | 57 | 57 | 57 |

The first eight rows vary order and interleaving at scale 64.
After a single early duplicate, credit 1 converts on notification
three and spends 3,628 instead of 741. On the delayed case, 64
ordered insertions precede 64 duplicates of the last key. The best
cut converts after 63, keeping that key out of the front. Credit
64 converts at 65, after paying the long search and with the
duplicate still in the front. On the alternating order the best
cut is 31. Increasing the credit to 128 delays conversion to 20
and recovers most of that saving.

The next two rows start with [1,…,64] and three duplicates of
64, illustrating the two continuations in the bound. The final
six rows use networks. In particular a decreasing batch on an
empty queue can acquire an increasingly long front by prepending.
On the reversed graph successive removals and a different initial
front instead favor immediate caching. Cancellation sends no
notifications. The overlap test includes a rank reached twice.

```sh
direnv exec . lake build Examples.WaitWork
printf 'import Examples.WaitWork\n#eval StackMachine.Wiring.Incremental.Chain.Joined.WaitWork.display\n' | direnv exec . lake env lean --stdin
```

In each row read the notification count M, never and immediate
costs, best cut (M+1 for never) and best cost. Each of the four
credit columns then gives a triple of conversion point (zero
for none), cost and peak entries.
