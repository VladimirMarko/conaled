# Split the initial queue from later arrivals

Keep the merged start as a list. Put new notifications in an
ordered map and coalesce ties when removing the minimum. On 513
gates per layer, reversing the assignment of consumers now changes
the queue bill from 45,378 to 46,973. The [delayed rear](pending-queue.md)
costs only 4,618 in increasing order but rises to 267,270 when
reversed. Use the rear when new maxima are predictable. The split
handles disorder at a price even in the favorable case.

## Preserve the schedule

The [shared loop](../../Applications/Parallel/PrefixPending.lean)
takes two operations. Remove a minimum or report exhaustion.
When the measured gate changed, insert a list of users. A relation
to the ordinary pending list must justify removal including the
residual relation, and extension including duplicate elimination.
`FrontierRun.agrees` then gives the same store and every ordered
pair of gate and change flag, for any gate reader, seeds, user
lookup and fuel. The old queue relates by its bounded list view.

For the [split queue](../../Applications/Parallel/PrefixSplit.lean)
the original list stays strictly increasing. Membership in either
collection counts, so a key can have two physical entries. On
notification test equality with the current list head first. A hit
does nothing. Otherwise insert in the map even if that key occurs
deeper in the list. Compare the list head with the map minimum
whenever both exist. Remove the smaller one or both on equality.
`removes` shows that this deletes exactly one logical key. Strict
ordering and equal membership force the same minimum and residual
list as ordinary insertion. `ordered` also transfers the increasing
visit theorem for a ranked graph with matching user lookup.

[Chain commands](../../Examples/WordSplit.lean) retain the existing
patch check. The two input buckets still use the same ordered union.
Command equality transfers arbitrary histories and fresh lookup.
Two branches test an old version and an edited one at the same
input. A four-gate control puts rank two in both collections and
notifies rank three twice through different gates. Each runs once.

## Logical charges

Keep the [prior comparison](pending-queue.md#what-is-charged).
All routes pay the same initial extraction, merging, changed-gate
user enumeration, gate updates, one pop per visit and a terminal
check. The replay always checks final exhaustion, including when
the scheduling loop itself would stop at zero fuel. The two-layer examples with 513 gates per layer still pay
4,108 for merging before common extraction. Count a visit and
an extracted cell per enumerated user plus the shared lookup paths.
The following prices omit these common charges.

The ordinary list pays its later comparisons and insertion cells.
The delayed queue adds its counted comparisons, insertion cells,
twice the reversed and recopied cells, one plus the initial length,
one per notification, fallback and visit, and one for termination.

For the split charge one for the initial empty map, two per
notification for the front shape and possible head comparison,
and one comparison whenever both minima exist. For every pop
including termination charge the left spine of the actual map
through the empty child. Pay four per insertion or erasure path
position, including the terminal leaf on missing insertion and
stopping at equality otherwise. One unit covers the visited position
and three allow for rebuilding a node and local rotations. Erasing
the minimum joins an empty left subtree to the right. It needs
no additional successor search. The driver probes the pinned
standard library tree without changing the scheduler.

These are logical allowances. No wall time, byte count or proof
about the implementation of balancing is implied. Comparison of
two natural numbers costs one unit. Path lengths depend on the
number and order of pending map keys. A very large sparse address
does not force a scan through smaller absent ranks. Bit operations
on wide numbers and the common trie lookup are separate.

The list shares its initial cells and all remaining suffixes.
Each distinct later key needs one live map node, even when the
same key is in the list. Between operations the two components
therefore hold at most twice the logical pending count. Keeping
past queue versions may also retain copied search paths. The probe
of live size and the independent list and rear replays are test
instrumentation.

## Replay

```sh
direnv exec . lake build Examples.WordSplitWork
printf 'import Examples.WordSplitWork\n#eval StackMachine.Wiring.Incremental.Chain.Joined.SplitWork.showSplit\n' | direnv exec . lake env lean --stdin
```

[Driver](../../Examples/WordSplitWork.lean) columns in order

* Start size, visits, changes, notifications.
* Ordinary comparisons and insertion cells.
* Rear comparisons, included cap tests, fallbacks, insertion cells,
  reversed cells and recopied front cells.
* Skipped head duplicates, comparisons of minima, minimum probes,
  erase and insert path positions, ties removed, peak map nodes
  and peak list cells plus map nodes together.

```text
[1, 2, 2, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 4, 1, 1, 0, 1, 1]
[1, 2, 2, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 4, 1, 1, 0, 1, 1]
[1, 2, 2, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 4, 1, 1, 0, 1, 1]
[8, 16, 16, 8, 56, 64, 15, 8, 0, 8, 8, 0, 0, 7, 47, 16, 25, 0, 8, 8]
[8, 16, 16, 8, 35, 36, 42, 7, 6, 29, 1, 6, 0, 7, 51, 17, 25, 0, 8, 8]
[8, 16, 16, 8, 47, 52, 28, 8, 3, 17, 5, 2, 0, 7, 47, 16, 24, 0, 8, 8]
[65, 130, 130, 65, 4160, 4225, 129, 65, 0, 65, 65, 0, 0, 64, 665, 260, 439, 0, 65, 65]
[65, 130, 130, 65, 2144, 2145, 2208, 64, 63, 2081, 1, 63, 0, 64, 772, 267, 439, 0, 65, 65]
[65, 130, 130, 65, 3168, 3201, 1186, 65, 32, 1089, 33, 31, 0, 64, 666, 264, 381, 0, 65, 65]
[513, 1026, 1026, 513, 262656, 263169, 1025, 513, 0, 513, 513, 0, 0, 512, 7947, 3309, 5664, 0, 513, 513]
[513, 1026, 1026, 513, 131840, 131841, 132352, 512, 511, 131329, 1, 511, 0, 512, 9498, 3320, 5664, 0, 513, 513]
[513, 1026, 1026, 513, 197376, 197633, 66818, 513, 256, 66049, 257, 255, 0, 512, 7946, 3311, 4774, 0, 513, 513]
[513, 513, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 514, 0, 0, 0, 0, 513]
[3, 4, 4, 3, 6, 5, 10, 3, 2, 3, 1, 2, 0, 2, 10, 3, 4, 1, 2, 4]
[512, 513, 513, 512, 511, 1, 512, 1, 0, 1, 1, 0, 511, 0, 515, 1, 1, 0, 1, 512]
[513, 513, 513, 512, 512, 0, 512, 0, 0, 0, 0, 0, 512, 0, 514, 0, 0, 0, 0, 513]
[511, 512, 512, 511, 510, 1, 511, 1, 0, 1, 1, 0, 510, 0, 514, 1, 1, 0, 1, 511]
[513, 513, 513, 512, 512, 0, 512, 0, 0, 0, 0, 0, 512, 0, 514, 0, 0, 0, 0, 513]
```

Each triple for 1, 8, 65 and 513 gives increasing, reversed and
interleaved orders. Interleaving assigns successive later gates
to first-layer ranks from alternating ends. The split costs 41,825
against 136,201 for the rear and 395,009 for ordinary insertion at
513. At eight the split loses all three comparisons. Swapping
inputs cancels all later work but still pays for 514 empty-map
probes. The next row is the four-gate collision. The last four
are the original and patched chain with just one or both inputs
changed. With both changed all 512 notifications stop at the list
head and the map stays empty. The split costs 1,539 against 512
for ordinary insertion. Avoiding tree searches still leaves the
cost of checking for an empty map.
