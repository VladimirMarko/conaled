# Count successful pairs during validation

One reader can obtain a useful width estimate from the checks it must
perform anyway. Increment a counter on each second success. On the mixed
trial this costs 5,443 units against 5,485 direct, 5,677 scan, 5,699 by
raw length and 5,519 with a paid group count. An already supplied exact
size wins at 5,371. The extra increments can also be wasted. Two late
rejections incur 62 of them with no branch savings.

## What a sample can hide

Keep the [one-reader problem and tariff](frame-width.md), including
signed submissions against both bags, acceptance, total, signed change
and positivity after each batch. Start cold with no demand for a terminal
trace. Let n count keys, r raw changes and k emitted groups. Consider
deterministic memoryless selection between direct and scan given n and r
only. Even with a free decision, the best worst-case factor against a
supplied exact count is 25/24. Fixed direct attains this bound by
[direct_bound](../../Applications/Incremental/Matching/Frame.lean).

For the converse take n ≥ 2. Start empty and submit n identical frames
of length n.
Each change adds one occurrence to each bag. All frames activate. The
selector always makes the same choice. If direct, let the frame touch
every key once. If scan, repeat a single key n times.

| Keys per frame | Fixed choice including setup | Supplied exact including selection |
|---|---:|---:|
| n | 25n² + 23n + 5 | 24n² + 26n + 7 |
| 1 | 12n² + 35n + 5 | 9n² + 42n + 7 |

The ratios tend to 25/24 and 4/3. For either choice
[`obstruction`](../../Applications/Incremental/Matching/PairCount.lean)
checks the arithmetic for arbitrarily small positive reciprocal slack
after cross multiplication. The family argument uses the tariff and
the replay checks both workloads at n = 16.

Even a fixed number b of adaptive raw probes does not improve the
limit. Run the selector on distinct keys in order. If it scans, keep
the at most b probed entries and fill all unprobed positions with
copies of one key. The same probes see the same responses. Width is
now at most b+1, adding only O(bn) to the one-key history costs.
If it chooses direct retain the dense input. This argument even grants
free probes. It assumes positions in the original frame, no aggregate
metadata and no memory between decisions. A sample of already grouped
entries is a different observation. In the prefix trial eight distinct
keys precede 56 copies of the first key. Measuring just the first run
would also report one on the dense input.

## Reader and prices

Use the same two passes over the raw frame, summing into one scratch
and draining the first nonzero change for each key in order. Deliver
only a reference to this grouped list. When n is below 16 use fixed
direct. Otherwise compute floor(3n/8) once. The [reader](../../Applications/Incremental/Matching/PairCount.lean)
checks both coordinates at the first entry and only on success moves
to the second. Recur on the rest after two successes and add one to
the returned count. A final single entry contributes no increment.
This uses unrolled list matching, with the same tests, loop control
convention and unit arithmetic as the original validation. There is no
separate phase bit update per record. The recursive presentation can
retain one stack frame per pair. A counter passed forward can instead
accumulate these increments. No extra list or size header is needed.

On success the counter is floor(k/2). For a nonempty accepted batch
choose direct when this is at most the threshold, scan otherwise.
Rejection and empty success make no choice. The pair test can miss
a scan saving of at most four units near the boundary. The common
check stops at the first failure and the charged counter includes
all complete pairs before it. `audit_spec` proves these count and
visit bounds. On failure `audit_rejected` gives exactly floor((c−1)/2)
increments for c visits, including the failing visit. `receive_eq_packet` relates the implementation to the
ordinary reader supplied with the pair count, even on rejection.
`delivered` then gives every observation and the final invariant for
arbitrary histories by the same grouped packet law.

Charge the common setup 13n + 7(l+u) + 2l + 5 for initial bag sizes l
and u. Both selecting readers add two for setup and three per activation
to read the hint, compare and dispatch. Small devices using direct pay
neither charge nor increments. Device size is fixed at construction,
so the choice of implementation is static. For c checks the batch cost
before installation is 9r + k + 6c + 10. Even on rejection the extra
counter work is at most c/2. Since c ≤ k ≤ r, common work covers
at least 16c. An active batch pays 5k more for installation, so common
work covers at least 21k + 10. With exact selection add min(4k,3n) + 3.
With pairs add the chosen branch, floor(k/2) and three.

`rounded` bounds the active total by 31/30 times the exact total,
including the small-device alternative. `total_le` sums the comparison
for all batches and setup. The proof uses the logical tariff on the
grouped list at the evolving reader. The driver also checks those
totals against separate exact selection and the raw reference. There
is no machine timing claim. The gap between 31/30 and 25/24 depends
on the validator supplying a count at less than one unit per check.

## Replay

Build the [driver](../../Examples/PairWork.lean) and run it.

```sh
direnv exec . lake build Examples.PairWork
printf 'import Examples.PairWork\n#eval Examples.PairWork.display\n' | direnv exec . lake env lean --stdin
```

Read the first vector as keys, batches, raw records, groups, checks,
increments, increments wasted on rejection and strictly more expensive
branches than exact. The second gives direct, scan, supplied exact,
counted exact, copied raw length and the proposed reader.

```text
empty [0, 1, 0, 0, 0, 0, 0, 0] [15, 15, 17, 18, 19, 15]
small [15, 15, 225, 225, 225, 0, 0, 15] [5975, 5750, 5797, 6037, 5827, 5975]
boundary [16, 16, 208, 208, 208, 96, 0, 16] [5573, 5509, 5559, 5783, 5591, 5719]
dense [16, 16, 256, 256, 256, 128, 0, 0] [6773, 6517, 6567, 6839, 6599, 6695]
repeat [16, 16, 256, 16, 16, 0, 0, 0] [2933, 3637, 2983, 3015, 3719, 2983]
prefix [64, 2, 128, 16, 16, 8, 0, 0] [2265, 2585, 2273, 2291, 2597, 2281]
mixed [64, 4, 256, 144, 144, 72, 0, 0] [5485, 5677, 5371, 5519, 5699, 5443]
cancels [64, 5, 196, 3, 3, 0, 0, 0] [2690, 3066, 2698, 2706, 3084, 2698]
late [64, 3, 192, 192, 129, 62, 62, 0] [3561, 3561, 3563, 3758, 3569, 3625]
threshold [64, 6, 294, 294, 294, 146, 0, 2] [8247, 8223, 8243, 8543, 8255, 8397]
helpful [64, 12, 138, 138, 138, 64, 0, 0] [4407, 6159, 4317, 4467, 4341, 4381]
padded [64, 4, 256, 226, 226, 112, 0, 2] [6797, 6661, 6675, 6905, 6683, 6795]
sparse [64, 32, 32, 32, 32, 0, 0, 0] [1957, 7973, 2055, 2119, 2119, 2055]
```

The boundary case misses a four-unit saving on every activation.
The mixed case alternates collapsed and dense pairs of insertion and
removal. The helpful workload from the frame comparison has five
singleton pairs and one dense pair. Raw length costs 4,341 there,
less than pairs at 4,381 but more than supplied exact at 4,317. For
singleton updates alone, even the dispatch fee is too much.
