# When should a repair scan?

For [#1143](https://github.com/VladimirMarko/conaled/issues/1143), start
with the exact [matching-pair query](matching-pairs.md). The input is
two bags on n keys. Submit simultaneous signed changes in batches.
Check legality after grouping by key. Reject an illegal batch without
changing either bag. Each response gives acceptance of the batch, the
number of matching pairs, its signed change and the new positivity flag.
Preparation sees the initial bags alone. The online policy sees the state
and current batch, with no later commands.

The cost of choosing can reverse the result. For 32 alternating sparse
and dense edits on 64 keys, scanning from the lightweight layout takes
28,532 logical events. Choosing between algebraic repair and scanning
using a complete count of changed keys takes 28,566. Stopping the count
when the decision is fixed reduces this to 27,127. Both selectors choose
the same branch every time. For the auxiliary trace the best choice is
different again. A small change to the installation algorithm makes
switching unnecessary under the same prices.

## Which information must survive?

A calculation in [#1131](matching-pairs.md) supplies a rule for a scalar
body. Its soundness law establishes the *entire* new auxiliary payload
of a row as well as the change to the total. Store each pair of counts
with this payload. Also keep the exact total, clear grouping scratch
and the result of the most recent validity check. A second stage keeps
a copy of the total, receives only a signed difference and emits a Boolean.

[Scan](../../Applications/Incremental/Matching/Choice.lean) needs a way
to build the auxiliary payload from counts and read the contribution
from a canonical row. These choices can avoid unnecessary calculations.

* For the algebraic rule, save unit and multiply the counts on a scan.
* For the cached rule, save a fresh expression trace and read the root.
  An installation in scan mode must still restore every changed trace.

An accepted batch produces a list of distinct keys with nonzero net
changes. For each changed key, install the updated counts and restore its
payload. Leave the other rows intact. The scan folds the contributions
of these rows once. In repair mode, the ordinary update computes and
installs each difference, updating the total incrementally. Both restore
the canonical rows and the total for the same updated input. Hence
their entire indexes are equal. There is no additional assumption of
uniqueness for history-dependent caches in general.

The algorithm groups and checks once before choosing. Rejection emits
zero and keeps the old index. Empty net support succeeds without updating
rows. Both leave scratch clear. The actual response routes the single
difference through the original positivity stage. `play_eq` proves
agreement of the entire composed state after any prefix with any choices
by reducing one command at a time to [the original implementation](../../Applications/Incremental/Matching/History.lean).
`respond_spec` gives the observable response and next invariant against
enumerating matching pairs. The mathematical command representation
pairs a batch with the selector for that step. An offline schedule may
even insert a constant selector chosen using the future at every step.

[Two stale-cache tests](../../Examples/MatchingChoice.lean) show why the
proof needs the auxiliary data.

1. Start with (1,1) and (0,1). A scan moves the single left occurrence
   to the second key. The total stays at one. Delete it by repair.
   Keeping old traces with current counts makes the second contribution
   appear to change from zero to zero. That leaves total one and a true
   flag. Restoring both traces gives change −1, total zero and false.
2. Swapping (1,2) to (2,1) preserves one product. On a plain product the
   next nonzero update visits both arguments and can hide stale leaves.
   Use L × (R + 0) instead. A subsequent left increment misses the right
   subtree. With stale state the new product is 6. Correct repair gives 3.

## Local versus cumulative work

[The choice proof](../../Applications/Incremental/Matching/Policy.lean)
prices each accepted nonempty grouped list and its selected branch.
The same inputs produce the same grouped list on every legal route.
After each decision the entire restored state is identical, including
the flag. Thus the two continuations face the same remaining prices.
Induction on the history proves that minimizing each branch charge
minimizes the sum of those charges, even against selectors chosen
offline. Adding identical setup and observation charges preserves
this ordering. Discovery and selector overhead can differ between
policies and are accounted for below. Physical costs that depend on
earlier aliasing decisions would require additional state in the proof.

For k installed keys, keep the [previous tariff](matching-pairs.md#tariff-and-decision)
for L × R. Costs in this table are additional to the shared work.

| Layout | Repair | Scan | Repair through k at n = 64 |
|---|---:|---:|---:|
| Counts and total | 10k | 3n | 19 |
| With traces | 13k | 8k + 2n | 25 |

The algebra counts the three visits, four products and three additions.
A count scan reads, multiplies and adds once per row. Refresh visits
three nodes, checks a mask, repeats two count additions, multiplies,
constructs three nodes, combines masks, subtracts and adds. Saving a new
trace during installation takes eight events for visits, construction,
multiplication and mask union. Summing trace roots then takes two events
per row.

Both comparisons have the form a k + b k ≤ a k + c n, with b positive.
A full count computes k and compares b k with c n. The alternative
computes t = ⌊c n / b⌋ once. Drop t cells of the grouped list and test
for emptiness. Even if the list is much longer this answers exactly
whether k ≤ t. Lean proves both selectors equal to local minimization.
Finding the support and establishing validity still require the original
passes, including when this stopping rule chooses a scan.

## A specialization changes the menu

For this body, trace repair on a nonzero grouped change must hit the
product root. Reuse the new counts already computed by installation,
save a new trace, subtract the old root and add the difference. This
takes 10k beyond installation. The implementation shares the new counts
explicitly. Calling the old rule and separately adding the count change
during installation would pay twice. The new rule restores the same
payload. Since grouped keys are distinct, k ≤ n. Thus 10k ≤ 8k + 2n
and 10k ≤ 13k. This removes the trace crossover for these two competitors
without any need to discover k. Larger expressions with untouched
subtrees or a different multiplication cost need their own comparison.

## A decision affecting tomorrow

[The two-mode cost model](../../Examples/MatchingRetention.lean) permits
discarding validity after a scan. Keep physical trace slots but never
read stale values. In a cold state, scan counts or rebuild every trace
during the scan. Empty support and rejection preserve validity and have
no branch cost. Each accepted nonempty command can leave either mode.
The model allows either final mode. It assumes the original trace repair
and scan menu, before specialization.

| Prior state | Leave traces valid | Leave traces invalid |
|---|---:|---:|
| Valid | min(13k, 8k + 2n) | 3n + 1 |
| Invalid | 11n + 1 | 3n |

Changing mode costs one tag write. Rebuilding uses one read, eight save
events, one row write and one addition per key. Shared validation,
installation, output and mode dispatch cancel. These are prospective
branch prices. The two-mode comparison executes the cost recurrence,
without implementing a second storage system.

For each suffix compute two minima, one per starting mode. Minimize
current cost plus the suffix minimum for the resulting mode. Lean proves
the minimum is attained and no schedule costs less. With 64 keys and
valid traces a first change at 15 keys makes invalidation cost 193
and retention 195. If the next edit touches all 64 keys, the optimum
is 385 by invalidating. If it touches just one key, retention wins at
208. These can be the same first insertion into empty bags followed by
two different legal insertions. Even knowing the two-command horizon
cannot determine the optimal first choice. Starting cold, five singleton
insertions cost 960 by repeated scans and 757 by rebuilding on the first
and repairing thereafter. The checked `attained` example uses
`optimal` to show that 757 is the least cost of an actual schedule
in this model.

## Replay and cost comparison

In the [development shell](../../README.md#development-environment),
build with `lake build Examples.SwitchWork`. Supply this input to
`lake env lean --stdin`.

```lean
import Examples.SwitchWork
#eval Examples.SwitchWork.display
```

[The driver](../../Examples/SwitchWork.lean) compares both fixed choices
and both selectors on both layouts to direct enumeration at every step.
It also replays `bill` on each layout to check the fixed and minimum
branch charges against the independent support counts.
It reruns the original workload harness on the same commands and checks
the two fixed repair totals. Independently count the positions where
accepted pre- and post-batch counts differ. By exact grouping these are
the installed keys. Their number determines the branch under each rate.
The extra `bill` pass groups twice per step to examine the price and
then advance the state. It runs only as a check. Printing, reference
counts and comparisons between strategies are also outside the tariff.

The four lists give the following quantities.

1. Raw records R, grouped entries G, entries checked C through the
   first failure, installed entries K, batches B, accepted nonempty
   changes H and common update charge M.
2. Lightweight scan and direct formula from the previous trial.
3. On counts, number of repair selections, cells dropped by the
   bounded test, fixed repair, fixed scan on this layout, offline
   minimum, full count and bounded test.
4. The same quantities on traces.

The trailing number prices the fused trace repair. The replay checks its
four outputs too. On the alternating workload it takes 33,813 events,
beating the offline minimum of 33,861 for the original trace menu.
It improves the branch implementation available to that policy.

```text
transfer [3, 3, 3, 3, 2, 2, 81] [126, 150] [0, 0, 171, 153, 153, 166, 161] [0, 0, 188, 181, 181, 194, 189] 179
switch [130, 130, 130, 130, 4, 4, 2766] [3850, 4513] [2, 40, 5095, 4563, 4199, 4472, 4293] [2, 52, 5741, 5603, 5357, 5630, 5475] 5351
both [1040, 1040, 1040, 1040, 32, 32, 22128] [28532, 30245] [16, 320, 33557, 29301, 26389, 28566, 27127] [16, 416, 36933, 35829, 33861, 36038, 34791] 33813
repeat [256, 32, 32, 32, 32, 32, 2976] [9380, 4037] [32, 32, 4325, 10149, 4325, 4486, 4487] [32, 32, 4677, 8613, 4677, 4838, 4839] 4581
cancel [512, 0, 0, 0, 32, 0, 4896] [5156, 5733] [0, 0, 5925, 5925, 5925, 5926, 5927] [0, 0, 6181, 6181, 6181, 6182, 6183] 6181
reject [320, 24, 24, 16, 32, 16, 3416] [6748, 4365] [16, 16, 4605, 7517, 4605, 4686, 4687] [16, 16, 4909, 6877, 4909, 4990, 4991] 4861
sparse [32, 32, 32, 32, 32, 32, 960] [7364, 2021] [32, 32, 2309, 8133, 2309, 2470, 2471] [32, 32, 2661, 6597, 2661, 2822, 2823] 2565
narrow [608, 608, 608, 608, 32, 32, 13056] [19460, 18149] [32, 608, 20165, 20229, 20165, 21478, 21479] [32, 608, 22245, 23301, 22245, 23558, 23559] 20421
margin [832, 832, 832, 832, 32, 32, 17760] [24164, 24421] [0, 608, 27109, 24933, 24933, 26694, 26247] [0, 800, 29861, 29797, 29797, 31558, 31495] 27365
dense [2048, 2048, 2048, 2048, 32, 32, 43296] [49700, 58469] [0, 608, 64805, 50469, 50469, 54662, 51783] [0, 800, 71205, 65061, 65061, 69254, 66759] 65061
```

All costs include initialization. For l left and u right occurrences,
the lightweight scan starts at 2n + 7(l+u) + 2l + 3n + 4. An index pays
8n + 1 more for temporary rows, projections, summation and the initial
downstream copy. Add 3n on algebra and 7n on trace for tree processing.
The direct formula has no such surcharge. A warm comparison starts
after these costs. If the selection threshold also exists, subtract
its setup below.

For indexes M = 9R + G + 6C + 5K + 9B. This includes grouping, checking,
installation, subtraction, downstream addition and storage, test and
delivery. As before, charge the batch allowance even on rejection or
empty support. Control flow testing success and empty support is shared
dispatch. The lightweight scan omits 2B for the separate downstream
stage. Both fixed policies and the offline comparison specialize away
selector computation. For each accepted nonempty batch the full test
adds 2k + 3 events for visits and increments, multiplication, comparison
and dispatch. The bounded test adds 2 min(k,t) + 3 for visits and
decrements, stopping, emptiness and dispatch. Setup is one multiplication
for the full count, plus one division for bounded. The driver passes an
already lowered expression to the trace scan and the cached rule. As
in the original index, one-time source lowering is outside the data
tariff. The replay passes prepared thresholds to `byLength` and `byDrop`
before running each history. We charge each policy for its own setup
even when the test harness shares it. These are logical charges, with
no assumption that a compiler hoists work out of a loop. Counters price logical operations. Rates assume
constant-cost arithmetic, row access and word-size indices.

Transfer is the two-key stale control. Other rows start with empty bags
on 64 keys. Switch adds one occurrence on each side at the first key,
then at all keys, then undoes both in the same order. Both repeats this
block eight times. Repeat alternates eight identical records at one key
with their inverse. Cancel combines them in one batch. Reject cycles
through the inverse from empty, the positive batch, cancellation and
the inverse. The last four rows alternate insertions and removals on
the first 1, 19, 26 or 64 keys.

One four-command block illustrates setup. On an already prepared index,
the bounded algebra selector takes 4,293 − 1,029 − 2 = 3,262 events,
against 3,850 − 324 = 3,526 on the lightweight scan. Starting cold
reverses the ranking. At eight blocks the bounded policy has recovered
its setup, while counting every grouped key still loses by 34. The
narrow and margin workloads expose decisions whose small gain vanishes
in selector overhead. On sparse workloads the direct formula remains
a strong alternative.

The selectors retain a scalar threshold and a transient counter in
addition to the original index. Dropping a prefix only inspects links.
Both routes retain counts, scratch and totals, and the trace route
keeps three nodes per key for this body. A raw batch can leave both
the grouped list and recursive drain stack live. Old and new vectors
can coexist. No physical copy costs or peak bytes were measured.

[Word recognition](ordered-recognition.md) gives a counterexample to
generalizing this policy. Early changes with and without a nearby reset
can have identical positions but very different convergence distances.
Charging the better route after measuring both would hide discovery
work. Changing between a table tree and a prefix trace would also need
restoration. For [least reachability](least-reachability.md) the two
stack strategies already restore identical marks for the same graph.
The insertion bound selects the retained stack without paying to
predict the affected region. Neither comparison needs a generic policy
interface.
