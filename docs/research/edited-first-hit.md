# What must survive an edit to a first-hit scan?

Start at index zero with sum zero on 64 ones and threshold 32.
Changing cell 31 can change the answer.
Changing cell 32 cannot. In the second case one can skip the scan, yet
keeping the old cache untouched can give a wrong answer later.

For [#1163](https://github.com/VladimirMarko/conaled/issues/1163) use the
[bounded scan](first-hit-scan.md) and
[retained threshold repair](retained-first-hit.md). Fix start `i ≤ n`,
initial sum `a` and endpoint `n`. Replace either a threshold or one
natural contribution at a supplied `Fin n`. Observe the stopping index
and sum initially and after every command. There is no search for a
position, comparison of stores or rejection branch.

## Two dependencies

[EditedFirstHit](../../Applications/Resources/EditedFirstHit.lean) keeps
the vector and threshold plus the previous result and a count of valid
prefix sums. The pre-read guard visits positions in `[i,i+k)` on a run
of `k` steps. This determines **today's answer**. A cache of width `w`
depends on `[i,i+w)`, possibly longer. This determines **which sums can
be used again**.

* On a threshold request keep the cache. On an assignment before the
  start also keep it. Otherwise retain the first `min w (j-i)` cells
  for position `j`. This invalidates conservatively even on writing
  back the same value. No old contribution need be read.
* If the assignment is outside the visited interval, keep the output.
  `transport` moves the original measured loop derivation across agreement
  on its reads. This skips the scan but a shorter cache can still require
  a list traversal.
* Otherwise run the existing repair on the surviving sums. `retain` and
  `impact` supply validity. `process_good` preserves that validity and the
  loop derivation. `laws` packages the stateful interface with full
  replacement outputs. Apply `play_correct` at any prefix for first-hit
  minimality and compiled agreement under any representation agreeing
  on legal reads. `mixed` uses an array for that check.

For example, start at zero on `[0,2,0,3]` with threshold 5. Lowering
it to 1 leaves all four sums `[0,2,2,5]` intact. Write 7 at position
2. The answer stays `(2,2)`, but only `[0,2]` survives. At threshold
5 the new answer is `(3,9)` after one new read. The stale list would
give `(4,5)`. The checked `unused_tail` example exercises both results.

## How much information is necessary?

[FirstHitFuture](../../Applications/Resources/FirstHitFuture.lean)
specializes the [future observation test](repair-calculation.md).
For two inputs to agree under every continuation, `answers_iff` gives
exactly the following conditions.

1. Their contributions agree everywhere from `i` to `n-1`. One
   threshold request suffices to expose a difference. At every prefix
   of length `k`, test whether the returned index is at most `i+k`
   **and** the returned sum reaches the requested threshold. By
   `crossing` this tests whether the prefix sum including `a` reaches
   that threshold, even at exhaustion. All such comparisons determine
   each prefix sum. Successive differences recover each contribution.
2. The current thresholds agree on the possible guard tests. With no
   positions left every threshold agrees. With one left only the test
   against `a` matters. With at least two left all thresholds at most
   `a` agree and every larger value has its own class. Write the
   smaller active threshold minus `a` into the first position.
   Only the smaller threshold stops after one step.

The conditions survive a common assignment and imply equal observations.
By `shared`, any correct stateful implementation sharing a state between
two inputs must meet both conditions. The resident store counts as part
of that state. No requirement to duplicate it in a cache follows. The theorem
`short_witness` gives a distinguishing experiment of length at most one
for every distinguishable pair, even when the general coordinate bound
grows. With start and initial sum zero and two entries `[3,0]`, thresholds 1 and
2 give the same first answer. Change 3 to 1. Only threshold 2 visits
the final cell. With a single entry those two thresholds agree forever.

## When does reuse pay?

`total_reads` counts the initial reads too. Each update cuts the width
by its discarded cell count and then extends it once per new read.
Thus reads equal final width plus **all** discarded cells, at most
`n-i` plus that loss. With threshold edits alone the loss is zero.
Start at index zero with sum zero on `[0]` and keep threshold 1.
Every assignment to that cell costs a new read, independently of
its value (`unbounded_reads`). No fixed fuel bound on total reads
survives.

[FirstHitCost](../../Applications/Resources/FirstHitCost.lean) also
executes a policy that keeps just the input and output. It checks the
old stopping index directly, skips the same scans and runs native code
otherwise. `cheaper` proves the projection commutes with repair.
`stop_laws` certifies the smaller state at the same interface. Only
the proof needs a witness carrying a list.
`lower_bill` proves this policy saves at least one unit per command
plus a strict saving at initialization over the list throughout every
history. Use this policy when skipping matters at the following prices.
Fresh execution still avoids the interval checks when every edit hits.

The logical tariff extends [#696](retained-first-hit.md). All strategies
start with the supplied resident vector and threshold. Charge one for a
threshold overwrite or indexed write and two per emitted pair, including
the first. Each native run costs `10k+7` including the final guard.
A skip costs zero scan units.

* The lightweight policy adds two comparisons and one disjunction per
  point edit. Fresh always scans.
* The list starts with two extra units for empty cache and width.
  Its initial scan costs `13k+7`. On a command, including the write,
  allow two for a threshold (write and trim test), nine for a point
  (write, start comparison, subtraction, minimum, trim test, endpoint
  addition, two comparisons and disjunction). These fixed allowances
  include short-circuited tests. No list length computation is needed.
* Shortening to length `l` costs `1+2l` for termination, inspection and
  copying. A retained scan costs `11k+2d+7` for `d` new reads, plus
  one width addition. This includes one cons per step. With no trim
  and no scan the list is shared unchanged.

In addition to the vector's `n` entries and constant fields, retain at
most `n-i` sums. A cut and scan allocate `l+k` list cells when both
occur. Old and new lists can coexist. Native and lightweight runs keep
no sum list. Charge logical vector access, with no claim about physical
copying, recursion stack, arbitrary-precision arithmetic or elapsed time.
Record wiring and diagnostic counters are free.

## Replay

Run the [controls](../../Examples/StoreHit.lean) from the project root.

```sh
direnv exec . lake build Examples.StoreHit
printf 'import Examples.StoreHit\n#eval Examples.StoreHit.display\n' | direnv exec . lake env lean --stdin
```

Columns give size, start, initial sum, commands, fresh steps, skips,
visited steps after skipping (including initialization), copied cells
during cuts, discarded cells, new reads, final width and the three bills
for fresh, list and lightweight execution.

```text
tail [4, 0, 0, 3, 11, 1, 9, 2, 2, 5, 3, 149, 160, 125]
offset [4, 1, 1, 4, 11, 1, 10, 0, 3, 6, 3, 159, 188, 148]
fixed [4, 0, 0, 5, 14, 0, 14, 0, 0, 4, 4, 199, 233, 199]
early [64, 0, 0, 32, 1040, 0, 1040, 0, 1008, 1040, 32, 10729, 14171, 10825]
last [64, 0, 0, 32, 1056, 0, 1056, 992, 32, 64, 32, 10889, 14379, 10985]
next [64, 0, 0, 32, 1056, 32, 32, 0, 0, 32, 32, 10889, 779, 521]
warm [64, 0, 0, 34, 1152, 32, 128, 32, 32, 64, 32, 11869, 1988, 1501]
late [64, 0, 0, 32, 1056, 32, 32, 0, 0, 32, 32, 10889, 779, 521]
inactive [64, 0, 0, 32, 0, 32, 0, 0, 0, 0, 0, 329, 363, 201]
unbounded [1, 0, 0, 6, 7, 0, 7, 0, 6, 7, 1, 139, 222, 157]
```

The long cases alternate 2 and 1 for 32 writes at positions 0, 31,
32 or 63. Warm first raises the threshold to 64 then restores 32.
Inactive starts at threshold zero. At 31 the list saves 992 reads
over lightweight execution and costs 3,394 more units. A surcharge
greater than `3394/992` per contribution read reverses that comparison.
At three extra units the list costs 14,571 versus 14,153. At four
it costs 14,635 versus 15,209.
In `next`, both policies read 32 contributions and skip the scan
for every write at position 32, so the lightweight policy wins at
every surcharge.
In `warm`, the two extra threshold requests bring the total to 128
reads for the lightweight policy and 64 for the list. The list costs
487 more units before surcharges and wins above `487/64` per read. A change to the relative price of reads
requires a workload and a storage model to justify it.
