# Matching pairs under simultaneous edits

For [#1131](https://github.com/VladimirMarko/conaled/issues/1131), the same
first-order query yields two executable indexes. On the sparse trial with 64
keys and 32 edits, the algebraic route costs 2,309 logical events and subtree
refresh costs 2,661. A direct formula takes 2,021. Scanning the counts takes
7,364 and wins on dense edits. The choice of index and edit contract matters
even before choosing a scalar algorithm.

## What must survive an edit?

Count ordered pairs of equal keys, one occurrence from each of two lists.
A key with multiplicities 2 and 3 contributes 6. A self-join uses the left
bag twice and includes the diagonal. Each command is a list of signed
increments to both sides at keys in `Fin n`. Combine all records by key.
Accept precisely when all resulting multiplicities are nonnegative. Rejection
keeps the input and emits zero with a separate failure flag. Return the total,
its signed change and positivity after each command.

[The independent specification](../../Applications/Incremental/Matching/Bags.lean)
filters the right list for each left occurrence. `count_pairs` proves the
sum-of-products formula. `fresh_eq` connects final legal profiles back to
enumeration by expanding both bags. Neither expansion nor access to the
original lists occurs in repair.

Keeping only the answer fails even at zero. Empty bags and one unmatched
left key have zero pairs, then the same right insertion gives zero and one.
In fact **every** sufficient deterministic state without other input access
must distinguish all legal profiles. Subtract today's answer from tomorrow's
after inserting one left occurrence at a chosen key. That reveals its right
count. Reverse sides for the other count. `counts_determined` proves the
separation with legal probes alone. `stable_injective` applies the existing
[future-observation law](../../Applications/Incremental/Future.lean) to the
signed extension. These are distinguishability statements. Cell counts
depend on encoding, and positivity alone changes the question.

[Liu and Teitelbaum, §6.3, p. 19](https://www3.cs.stonybrook.edu/~liu/papers/Inc-SCP95.pdf#page=19)
augment a product of two lengths with their sum when both lists grow
together. On one key with product P and sum S, incrementing both sides by d
gives (P + dS + d², S + 2d). The [paired control](../../Examples/MatchingPairs.lean)
proves this equation. Counts (1,2) and (2,1) yield the same summary and the
same paired update. Adding only to the left gives products 4 and 3. That
rules out this summary alone here. Guaranteed paired insertions would make
it viable. Signed deletions would also require a legality check.

## What the calculation supplies

The author selects a finite sum over keys and supplies one integer body on
the pair of counts. The programmer supplies key encoding, grouping, vector
access, signed addition, the sum index and the primitive rules once. There
is no search for a grouping plan from nested loops. The two transformations
accept the same [first-order arithmetic](../../SquareKit/Arithmetic.lean),
including lets. [Lowering](../../Applications/Incremental/Matching/Scalar.lean)
interprets it with count leaves, literals, addition and multiplication,
using multiplication by −1 for negation. `lower_eq` uses the existing
representation homomorphism. The interpreter can share a Lean value at a
let, but each use is traversed separately. For `Arithmetic.shared` the
product in (LR)² + L occurs twice in the traversal. Charge the expanded
tree, which can grow exponentially in nested lets.

* **Finite differences.** A traversal computes each old value and its change.
  At a product with old factors a,b and changes u,v the change is
  av + ub + uv by [`mulMap.correct`](../../Applications/Incremental/Arithmetic.lean).
  Simultaneous insertion from zero needs the last term. This is the
  [bilinear identity in DBSP, Theorem 3.4](https://arxiv.org/pdf/2203.16684#page=4).
  Integer profiles support subtraction. Legality is checked separately.
  The traversal pairs value with change so composition does not need another
  recursive evaluation of the old children.
* **[Subtree refresh](../../Applications/Incremental/Matching/Refresh.lean).**
  Initialization constructs a trace at each key with values and two dependency
  bits at internal nodes. On a disjoint mask keep the subtree. Otherwise visit
  both children, refresh arguments, retain literals, rebuild each affected
  operation and subtract the old root once. On L² + R² a left edit skips
  the right product and both its arguments. A single LR rarely offers such
  pruning. `refresh_save` gives equality to the entire fresh trace, even
  when the old and new products agree. The swap control tests the next edit.
* **Direct specialist.** For LR alone use ub + (a+u)v, skipping zero
  factors u or v. The order includes uv once. This handwritten rule fits
  the same local contract and bypasses expression traversal.

[Giarrusso, Régis-Gianas and Schuster, §4.3](https://pl.cs.uni-tuebingen.de/publications/giarusso19incremental.pdf#page=22)
already group bags, merge indexes and sum products. Unit payloads give this
query. Their input program makes indexing explicit and uses collection
primitives with derivatives. Their benchmark inserts one order on one side.
[Theorem 3.7](https://pl.cs.uni-tuebingen.de/publications/giarusso19incremental.pdf#page=18)
relates applicable changes and updated caches under convergence in their
calculus. Here structural recursion suffices for finite bodies, batches and
histories. The dependency masks and dense vectors are local choices. A
comparison on large subtrees with frequent mask misses or a sparse key
universe with a measured dictionary could change the recommendation.

## From a local rule to an observed history

`Sound` requires the initial contribution, the next auxiliary state as if
initialized anew and the exact contribution difference for any integer
increment. The [index](../../Applications/Incremental/Matching/Index.lean)
stores both counts and this auxiliary state per key, with one total.
`tick_valid` uses [single assignment](../../Applications/Incremental/VectorSum.lean)
to update the sum. Induction gives `apply_valid` even for repeated keys.

[Grouping](../../Applications/Incremental/Matching/Batches.lean) uses a
reusable vector of zero pairs. Accumulate, revisit the raw keys in order,
clear on every visit and emit only nonzero slots. `group_spec` establishes
exact support, distinctness, unchanged net effect and clear scratch.
`check_iff` needs distinctness and a legal old profile. Checking each record
against old counts would accept two individual deletions of the same last
copy. Sequential checking could reject a negative prefix that later cancels.

[Submission](../../Applications/Incremental/Matching/History.lean) checks
before installing anything. `attempt_spec` proves the flag, the zero-change
rejection case, restoration and the boundary equation. Initialization
accumulates raw occurrences. `start_eq` links that implementation to the
semantic initializer. [Stateful composition](../../Applications/Incremental/Stateful.lean)
feeds only the difference to a second stage retaining its own integer and
returning a replacement Boolean. `history` proves the invariant, raw answer,
positivity, next flag, additive change and downstream result at any prefix.
The specification can inspect every key. The repair never calls it.

[Clients](../../Examples/MatchingPairs.lean) specialize that theorem to
enumeration and self-matches. Replacing LR with LL changes the body and
the link to enumeration. Both occurrences receive the same change, giving
2au + u². The same code still updates right counts for legality. A pure
right change misses the dependency mask for LL and leaves its trace intact.

## Replay

In the [development shell](../../README.md#development-environment) run
`lake build Examples.MatchingWork`, then `lake env lean --stdin` with this input.

```lean
import Examples.MatchingWork
#eval Examples.MatchingWork.display
```

[The driver](../../Examples/MatchingWork.lean) compares initialization and
every prefix against direct enumeration with independent per-key sums over
raw edits. It checks resulting counts, flag, total, difference and Boolean.
The driver exposes the emitted difference before the downstream stage consumes
it. The checked projection recovers the ordinary pipeline step.
The scan uses the shared grouping and check, updates just the changed count
rows and folds the vector after nonempty accepted changes. It reuses its
answer on rejection and empty support. The hand history starts empty, adds
a left key and its match, inserts a fresh pair, adds then removes a duplicate,
cancels a temporary deficit, submits an empty list, rejects a double deletion
with another key's insertion and continues.

```text
hand [9, 11, 8, 8, 6, 4, 3, 6] [298, 331, 363, 389] 33 3
swap [2, 2, 2, 2, 2, 2, 1, 2] [94, 113, 124, 134] 7 3
cold [1, 1, 1, 1, 1, 1, 1, 1] [544, 874, 1069, 1328] 1 1
sparse [32, 32, 32, 32, 32, 32, 32, 32] [7364, 2021, 2309, 2661] 16 0
left [32, 32, 32, 32, 32, 32, 0, 32] [7812, 2405, 2757, 3109] 1024 0
repeat [32, 256, 32, 32, 32, 32, 32, 32] [9380, 4037, 4325, 4677] 1024 0
cancel [32, 2048, 0, 0, 0, 0, 0, 0] [18980, 19557, 19749, 20005] 0 0
dense [32, 2048, 2048, 2048, 2048, 2048, 2048, 32] [49700, 58469, 64805, 71205] 65536 0
```

The first list gives batches B, raw records R, grouped nonzero entries G,
entries checked C, entries installed K, installed left and right nonzero
components U and V, and batches with installations H. The second gives
cumulative events for scan, direct, algebra and cache. The last two numbers
are pair comparisons for one enumeration per observation and the final
answer. The driver also expands bags, recomputes old answers, checks rows
and replays grouping for instrumentation. Those checks are outside the
four algorithms. Pair comparisons omit expansion and materialization, so
they are separate from the event totals.

Hand uses two keys and swap uses one. All other trials use 64 keys.
Cold inserts a pair once. Sparse alternates insertion and deletion at one
key 16 times. Left starts with one right occurrence at each key and toggles
one left. Repeat alternates eight identical records and their inverses.
Cancel sends 32 negative and 32 positive left records at one key in every
batch. Dense toggles both sides at every key together.

## Tariff and decision

These estimates come from replay volumes. They omit timing and machine
bounds. Count one event per vector probe or write of a whole row, list
record read or construction, integer operation, specified test, expression
or trace node visit or construction, and mask union. Count a pair zero test
or mask decision as one bundled test. Field access, loop control, pointer
traffic and transient scalar registers are free. Charge both sign checks
per checked entry even on a short circuit. Count one-time lowering separately
as a source traversal with environment accesses and allocation of tree nodes
for primitives. For LR both generated routes prepare two argument leaves
and a product, shared across keys. The table begins with these fixed programs
available and includes all data-dependent setup.

For n keys and initial lengths l and u, the common charge is

```text
2n + 7(l+u) + 2l + 3n + 4
+ 9R + G + 6C + 5K + 7B
```

* Allocate and zero counts and scratch. Read and tag each occurrence,
  reread it, probe, add twice and write. Appending copies the left list.
  Scan n rows once for lookup, multiplication and addition. Store the initial
  total, test positivity and deliver both observations.
* Read, probe, add twice and write per raw record. Read, probe, test and
  clear again on drain. Construct G records. Each validation reads a record,
  probes, adds twice and checks both signs. Installation rereads, probes,
  adds twice and writes. Each batch stores a total, subtracts, tests
  positivity and delivers four fields. Charge that allowance on no-ops too.

Add the following amounts for each execution.

| Route | Extra events |
|---|---|
| Scan | 3nH for row reads, products and summation |
| All three indexes | 8n + 1 + 2B for temporary vector writes, projection to final rows (read and write), conversion to list, mapping and summing (five visits per key), initial downstream copy and subsequent downstream addition and storage |
| Direct, beyond index | 4K + U + 2V for two tests, joining terms, adding into the total, nonzero products and computing the updated left factor when needed |
| Algebra, beyond index | 3n + 10K for initial tree visits, then three visits, four products including the old value and three additions per installation |
| Cache, beyond index | 7n + 13K for initial visits, trace construction and mask union, then three visits, one mask test, two repeated count additions, one multiplication, three trace nodes, one mask union, one subtraction and one addition |

For one simultaneous insertion or deletion per batch at 64 keys, scan spends
192 extra events per batch. Direct spends 513 up front and 9 per batch.
Algebra spends 705 and 12, cache 961 and 15. They first beat scan after
3, 4 and 6 batches respectively. Dense algebra loses even on arithmetic
alone. Cancellation still pays for both raw passes. For this shallow query
use the direct formula when available and algebra for the calculated sparse
route. Refresh could gain from larger independent branches or expensive
products. Each cached installation saves three products versus algebra.
With everything else fixed at one, a multiplication weight above
1 + (4n/K + 3)/3 offsets the additional cache setup and per-edit work
for K positive.

Each route retains n count pairs, n scratch pairs and a total. The indexes
also retain a downstream total and the last flag. Unit adds no payload.
The cache has three trace nodes per key including two repeated count values,
a product and an internal mask. Setup uses temporary occurrence lists and
the indexes also materialize a vector and lists of length n. Repair uses
at most one grouped list entry per net key and drain stack proportional to
raw batch length. Expression recursion needs stack proportional to tree
height. No future batch is required.

The tariff assumes indexed access, fixed-size key operations and logical
writes. Integer bit costs grow with magnitude. A full copy on each vector
write during repair adds n row copies per write, or n(2R + K) extra units
at one per copy. This is common only for equal row costs. For sparse, even
one extra full copy of wider cached rows per command adds 2,048 units.
No uniqueness of Lean arrays or physical sharing across versions is assumed.
