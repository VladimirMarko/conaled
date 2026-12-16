# Choose the exact branch as validation ends

An unrolled block of four validation sites already knows how
many complete blocks have passed. At the end of the list, the
site that sees the empty tail also knows the residue. Compile
the width threshold into a choice of comparison at each site.
The reader can then recover the exact decision without computing
a length or taking a second pass.

## From an inequality to a program

Let n be the number of keys, k the number of emitted groups and
t = ⌊3n/4⌋. The grouped update costs 4k by direct lookup or 3n
by scan on an accepted nonempty cold batch. Prefer direct on a tie.

Pick a positive block length b and write t = bq + r with r < b.
Duplicate the validation site b times. Each has the following code.

* If no entry remains, site i returns direct when c ≤ q for
  i ≤ r, and when c < q for i > r. These are different exit
  instructions. There is no dynamic comparison with r.
* Otherwise test the next entry against both counts. Reject
  immediately if it fails. On success jump to the next site,
  or at the last site increment c and jump to the start.

Start at site zero with c = 0. The cost of increments is exactly
⌊k/b⌋ on success and ⌊(v−1)/b⌋ when visit v is the first failure.
In particular a failure at the last site never pays for that block.
The reader skips execution on an empty packet. For example, with
b = 4 and t = 6 the last two sites both see count one after six
and seven successes respectively. Site two selects direct and
site three selects scan.

The [proof](../../Applications/Incremental/Matching/Block.lean)
first relates the emitted site program to a counter with an explicit
phase. After j successes the count and phase represent j = bc + i.
`run_spec` allows nonzero initial values and proves both the result
and the final count. `step_eq` agrees with the ordinary receiver given
the exact grouped length. This includes refusal, zero groups and
both starting trace modes. `delivered` then applies to every correct
start and every history of signed changes to both bags. It gives
the final invariant and every acceptance flag, count, signed change
and positivity response.

## What unrolling costs

Use the [one-reader tariff](pair-count.md#reader-and-prices) from
a cold start. Also charge every reader two per packet to retain
and release the grouped head, in addition to the reference delivery
already included. This pins up to k cells through validation and
any installation. There is no need to copy the prefix. A caller
without persistent lists must still buffer the groups. The driver
retains the whole history, with G grouped cells for a total of G
groups across packets. Installation revisits the grouped list on
success just as with the other readers.

Use a fixed compiled template with b bodies and fixed jumps. Its
code size grows linearly in b. Compared with ordinary exact selection,
pay two to obtain q and r from t, and two per site to compare its
index with r and install the appropriate exit instruction. This
assumes the validation bodies and jumps for b were built in advance.
Generating them on demand would add at least b more site writes.
Keep q and one working counter. Each activation pays three units
for reading the count, comparing and dispatching. As in the pair
reader, initializing at literal zero and ordinary loop control have
no separate charge. The program position records phase with b
possibilities. Saving an interrupted validator would also have to
preserve this position, the count and the remaining list cursor.

The Lean interpreter represents the position by a finite index
and uses functions for the site array. The charges are for the
specialized program, with direct control transfers and the exit
choice already installed. Running this interpreter literally may
compute a successor or take a remainder during execution. No claim
about generated machine instructions or timing follows.

Let P include the supplied exact count, setup and the two extra
reference charges. With R raw changes, G groups, V visits and W
increments, the block total and bound are

    P + 2 + 2b + W
    16b W ≤ 9R + G + 6V ≤ P.

Indeed b times each increment count is at most visits, and visits
are bounded by groups, in turn bounded by raw changes. The first
inequality is checked per batch in `overhead` and summed in the
driver. Thus the excess fraction beyond setup is bounded by
1/(16b) of P. Paid exact selection in the producer adds G increments
and one header store per packet to P. A larger block wins over a
smaller one exactly when the saved increments exceed the additional
site setup. Even at fixed G, where the rejections occur matters.

## Replay

Use the [same thirteen histories](../../Examples/PairWork.lean)
including the two rejections after 63 successes and the immediate
rejection that follows them in late, cancellation,
repeated keys and the first key count where pairing switches
from its small-device fallback. Block selection runs at every
device size.

| Workload | Supplied | Counted | Pairs | Block 2 | Block 4 | Block 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| empty | 19 | 20 | 17 | 25 | 29 | 37 |
| small | 5827 | 6067 | 6005 | 5938 | 5882 | 5860 |
| boundary | 5591 | 5815 | 5751 | 5693 | 5649 | 5625 |
| dense | 6599 | 6871 | 6727 | 6733 | 6673 | 6649 |
| repeat | 3015 | 3047 | 3015 | 3021 | 3025 | 3033 |
| prefix | 2277 | 2295 | 2285 | 2291 | 2291 | 2297 |
| mixed | 5379 | 5527 | 5451 | 5457 | 5425 | 5415 |
| cancels | 2708 | 2716 | 2708 | 2714 | 2718 | 2726 |
| late | 3569 | 3764 | 3631 | 3637 | 3609 | 3601 |
| threshold | 8255 | 8555 | 8409 | 8407 | 8337 | 8309 |
| helpful | 4341 | 4491 | 4405 | 4411 | 4383 | 4375 |
| padded | 6683 | 6913 | 6803 | 6801 | 6749 | 6729 |
| sparse | 2119 | 2183 | 2119 | 2125 | 2129 | 2137 |

At the threshold the two-site program beats pairs by two.
It corrects two missed decisions worth four each and pays six
for setup. In the late rejection workload blocks of eight spend
14 increments before rejecting, compared with 62 for pairs.
On sparse frames of length one even blocks of two spend no
increments, so larger blocks only add setup. The supplied count
remains cheaper than all three block programs.

```sh
direnv exec . lake build Examples.BlockWork
printf 'import Examples.BlockWork\n#eval Examples.BlockWork.display\n' | direnv exec . lake env lean --stdin
```

The [driver](../../Examples/BlockWork.lean) prints the two previous
vectors followed by one per block length in ascending order. Each
additional vector gives increments, wasted increments, block total
and counted exact total. Add twice the number of batches to each
policy total to get the table. The driver compares stored rows and
outputs with the raw reference, accepted decisions with the grouped
length threshold and increments with the number of successful visits
divided by the block length. It computes the totals from those counts
and checks the aggregate overhead bound. The counted exact total
should match the fourth entry of the second vector. Verification
work is excluded from the tariff.
