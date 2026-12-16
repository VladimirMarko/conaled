# Switch queues at the first slow insertion

Start with a [delayed rear](pending-queue.md). A notification is
cheap when the rank is at or before the front head, or above the
saved upper bound. On the first other notification, materialize
the pending list once and put subsequent arrivals in a
[separate map](split-queue.md). This can switch on a duplicate
or a loose bound. It never guesses whether disorder will persist.

## Cache the minimum

Keep the least key of the map, or none for an empty map. A new
insertion uses one comparison with the old minimum when present.
A front-head duplicate leaves the map alone. Use the same
[`popUsing`](../../Applications/Parallel/PrefixSplit.lean) with
either a fresh or a cached minimum. Compare the removed key
with the cache. A match means the map has lost its minimum, even
when the front had the same key. Only then descend the new map.

The [proof](../../Applications/Parallel/PrefixAdaptive.lean) relates
the cache to the actual map minimum and the split queue to the
ordinary list. Before switching, use the existing bounded rear view
with a strictly increasing logical list. Conversion moves that list
into the split front and starts an empty map. Removal and extension
preserve the relation, so `FrontierRun.agrees` gives the same store
and every gate and change flag at arbitrary fuel. Starting directly
in cached mode also works. No rank-width or graph-size bound is
needed for this simulation.

## Charge the guess

Keep the [previous tariff](split-queue.md#logical-charges) including
common extraction, initial union, visits, updates, user enumeration
and termination. Keep rank comparisons at unit cost regardless of
bit width. The totals below show only the queue-specific portion.

* Initialization costs one plus the initial length for the rear or
  two for starting directly with the empty map and empty cache.
* In both new runs charge one mode test per notification and pop
  including the final empty pop. Add one shape test per pop for
  the rear or the cached option.
* For a rear notification test the cap, then if the rank is at most
  the cap allow two units to inspect and compare the head. This
  discovers whether to switch. If staying, also pay the original
  head shape and rank tests, cap comparison if reached, and a
  cell when adding a new key. The code repeats these tests.
* Pay two per rear cell reversed and two per front cell copied.
  At conversion allow three extra units for checking rear shape,
  initializing map and initializing cache. Include the triggering
  rank in map-mode notifications.
* A cached pop compares minima when both are present and checks
  whether to refresh on each success. A cached insertion allows
  two for the head test and two more if the map receives the key,
  covering the cache test and comparison. Pay four per insertion
  and erasure path position and one per refreshed minimum path
  position as in the original map tariff.

Between steps the rear holds one list cell per pending key and a
bound. After conversion there are at most two entries per pending
key plus one optional minimum and a mode tag. Retaining a version
can pin both the original lists and their converted copies, or
copied tree paths. A branch from before conversion may pay for
conversion again. Count a saved queue root per retained version. With H
saved versions and peak P total entries in a single version,
allow H times P entries plus H fixed-size descriptors even
without sharing. For example, in the final inversion at 513
the last first-layer pop leaves an empty front and 512 ranks
on the rear. Saving this queue and the converted result pins
512 rear cells, 512 new front cells and one map entry.
Each independent replay from the saved rear pays 1,024 again
for the reversal alone.
Tree paths depend on live keys. The probe's independent minimum
check and cell counts are instrumentation. These are logical
charges with no timing claim.

## Results

At 513 ranks per layer the following totals include conversion
and cache maintenance.

| Arrival order | Rear | Split | Cached immediately | Switch |
| --- | ---: | ---: | ---: | ---: |
| Increasing | 4,618 | 45,378 | 45,864 | 6,671 |
| Reversed | 267,270 | 46,973 | 45,918 | 47,880 |
| Even offsets up, odd down | 136,201 | 41,825 | 42,315 | 25,241 |
| Alternating extremes | 397,831 | 47,813 | 47,963 | 49,824 |
| Final pair inverted | 5,640 | 45,378 | 45,864 | 7,709 |

The last inversion triggers conversion on notification 513.
The delayed rear itself needs only one slow insertion. Switching
then buys tree handling for one key and still pays for guessing.
The alternating extremes switch on notification three. By
contrast the rising even offsets postpone conversion until
notification 258. This avoids many map insertions and avoids
the long repeated list walks that follow the change of direction.

Caching alone cuts the reversed minimum probes from 9,498 to
3,823 path positions, a single descent after each erasure. It wins narrowly on that
order, but even when no tree node is ever inserted the wrapper
still checks the mode. On the chain with 512 duplicate heads,
the split costs 1,539, immediate caching 3,079 and switching 4,614.
On the four-gate control the split coalesces one tie. The switch
coalesces two because conversion puts an earlier arrival in the
front before its next notification. Both still visit four gates.
Cancellation leaves the map empty and the delayed rear untouched
by any new notification.

## Replay

[Driver](../../Examples/WordSwitch.lean)

```sh
direnv exec . lake build Examples.WordSwitch
printf 'import Examples.WordSwitch\n#eval StackMachine.Wiring.Incremental.Chain.Joined.SwitchWork.display\n' | direnv exec . lake env lean --stdin
```

For each size 8, 65 and 513, the five rows follow table order.
Then come cancellation, the four-gate tie, and the chain. Each row
begins with the [20 original columns](split-queue.md#replay).
Two groups of twelve follow, first immediate caching and then
switching. Each gives discovery tests, repeated rear tests, cheap
insertion cells, reversed rear cells, copied front cells, first
switch notification (one-based or zero for no switch), cache
and head tests in map mode, erasure positions, insertion positions,
minimum refresh positions, peak total entries and ties removed.

```text
[8, 16, 16, 8, 56, 64, 15, 8, 0, 8, 8, 0, 0, 7, 47, 16, 25, 0, 8, 8, 0, 0, 0, 0, 0, 0, 55, 16, 25, 21, 8, 0, 8, 23, 8, 8, 0, 0, 0, 0, 0, 0, 8, 0]
[8, 16, 16, 8, 35, 36, 42, 7, 6, 29, 1, 6, 0, 7, 51, 17, 25, 0, 8, 8, 0, 0, 0, 0, 0, 0, 55, 17, 25, 21, 8, 0, 4, 3, 1, 1, 6, 2, 55, 13, 21, 17, 8, 0]
[8, 16, 16, 8, 47, 52, 28, 8, 3, 17, 5, 2, 0, 7, 47, 16, 24, 0, 8, 8, 0, 0, 0, 0, 0, 0, 55, 16, 24, 21, 8, 0, 8, 15, 5, 5, 2, 6, 30, 4, 6, 5, 8, 0]
[8, 16, 16, 8, 50, 52, 52, 8, 6, 38, 2, 5, 0, 7, 47, 16, 26, 0, 8, 8, 0, 0, 0, 0, 0, 0, 55, 16, 26, 21, 8, 0, 5, 6, 2, 2, 5, 3, 49, 11, 17, 14, 8, 0]
[8, 16, 16, 8, 56, 63, 22, 8, 1, 14, 7, 0, 0, 7, 47, 16, 25, 0, 8, 8, 0, 0, 0, 0, 0, 0, 55, 16, 25, 21, 8, 0, 10, 21, 7, 7, 0, 8, 19, 1, 1, 1, 8, 0]
[65, 130, 130, 65, 4160, 4225, 129, 65, 0, 65, 65, 0, 0, 64, 665, 260, 439, 0, 65, 65, 0, 0, 0, 0, 0, 0, 454, 260, 439, 319, 65, 0, 65, 194, 65, 65, 0, 0, 0, 0, 0, 0, 65, 0]
[65, 130, 130, 65, 2144, 2145, 2208, 64, 63, 2081, 1, 63, 0, 64, 772, 267, 439, 0, 65, 65, 0, 0, 0, 0, 0, 0, 454, 267, 439, 325, 65, 0, 4, 3, 1, 1, 63, 2, 511, 261, 431, 318, 65, 0]
[65, 130, 130, 65, 3168, 3201, 1186, 65, 32, 1089, 33, 31, 0, 64, 666, 264, 381, 0, 65, 65, 0, 0, 0, 0, 0, 0, 454, 264, 381, 324, 65, 0, 36, 99, 33, 33, 31, 34, 319, 107, 173, 133, 65, 0]
[65, 130, 130, 65, 3199, 3201, 3201, 65, 63, 3073, 2, 62, 0, 64, 714, 278, 475, 0, 65, 65, 0, 0, 0, 0, 0, 0, 454, 278, 475, 337, 65, 0, 5, 6, 2, 2, 62, 3, 505, 263, 457, 320, 65, 0]
[65, 130, 130, 65, 4160, 4224, 193, 65, 1, 128, 64, 0, 0, 64, 665, 260, 439, 0, 65, 65, 0, 0, 0, 0, 0, 0, 454, 260, 439, 319, 65, 0, 67, 192, 64, 64, 0, 65, 133, 1, 1, 1, 65, 0]
[513, 1026, 1026, 513, 262656, 263169, 1025, 513, 0, 513, 513, 0, 0, 512, 7947, 3309, 5664, 0, 513, 513, 0, 0, 0, 0, 0, 0, 3590, 3309, 5664, 3813, 513, 0, 513, 1538, 513, 513, 0, 0, 0, 0, 0, 0, 513, 0]
[513, 1026, 1026, 513, 131840, 131841, 132352, 512, 511, 131329, 1, 511, 0, 512, 9498, 3320, 5664, 0, 513, 513, 0, 0, 0, 0, 0, 0, 3590, 3320, 5664, 3823, 513, 0, 4, 3, 1, 1, 511, 2, 4095, 3311, 5653, 3813, 513, 0]
[513, 1026, 1026, 513, 197376, 197633, 66818, 513, 256, 66049, 257, 255, 0, 512, 7946, 3311, 4774, 0, 513, 513, 0, 0, 0, 0, 0, 0, 3590, 3311, 4774, 3816, 513, 0, 260, 771, 257, 257, 255, 258, 2559, 1447, 2451, 1694, 513, 0]
[513, 1026, 1026, 513, 197631, 197633, 197633, 513, 511, 196609, 2, 510, 0, 512, 8382, 3408, 6065, 0, 513, 513, 0, 0, 0, 0, 0, 0, 3590, 3408, 6065, 3912, 513, 0, 5, 6, 2, 2, 510, 3, 4089, 3392, 6038, 3894, 513, 0]
[513, 1026, 1026, 513, 262656, 263168, 1537, 513, 1, 1024, 512, 0, 0, 512, 7947, 3309, 5664, 0, 513, 513, 0, 0, 0, 0, 0, 0, 3590, 3309, 5664, 3813, 513, 0, 515, 1536, 512, 512, 0, 513, 1029, 1, 1, 1, 513, 0]
[513, 513, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 514, 0, 0, 0, 0, 513, 0, 0, 0, 0, 0, 0, 513, 0, 0, 0, 513, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 513, 0]
[3, 4, 4, 3, 6, 5, 10, 3, 2, 3, 1, 2, 0, 2, 10, 3, 4, 1, 2, 4, 0, 0, 0, 0, 0, 0, 18, 3, 4, 3, 4, 1, 4, 3, 1, 1, 2, 2, 14, 2, 3, 3, 4, 2]
[513, 513, 513, 512, 512, 0, 512, 0, 0, 0, 0, 0, 512, 0, 514, 0, 0, 0, 0, 513, 0, 0, 0, 0, 0, 0, 1537, 0, 0, 0, 513, 0, 1536, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 513, 0]
```
