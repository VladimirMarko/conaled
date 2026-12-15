# Repairing least reachability

For [#1133](https://github.com/VladimirMarko/conaled/issues/1133), consider
a directed graph on `Fin n`, a fixed source s and commands assigning
presence or absence to one edge. Duplicate insertions and missing deletions
are legal. Report every reachable vertex at initialization and after
each command, including s by the empty path.

A pointwise increase lets us start the new computation at the old answer.
Computing only the difference needs more. On a new bridge into a chain
of 31 vertices, the warm scan saves one round but still examines 527
successor entries over the trial. Retaining marks and exploring new
vertices examines 30. The comparison includes initialization.

## The calculation from order

Write F(X) = {s} ∪ successors(X). Its [least fixed point](../../Applications/Incremental/Reach/Semantics.lean)
is exactly finite reachability. Path induction puts every reachable vertex
in every set closed under F. Splitting off the final edge proves the
converse fixed-point equation for paths. This specification uses
`Relation.ReflTransGen`, independent of any iteration or traversal order.

[SelectedFixedPoint](../../SquareKit/SelectedFixedPoint.lean) chooses
the supremum of continuous approximants on partial orders with bottom.
An edge edit need not intertwine the two operators and the supremum is
noncomputable there. For the complete lattice of vertex sets use Mathlib's
`OrderHom.lfp`, monotonicity of selection, the fixed-point equation and
leastness among pre-fixed points.

[The reusable law](../../Applications/Incremental/Growth.lean) starts with a
monotone G and an x satisfying

```text
x ≤ G(x)     and     x ≤ lfp(G).
```

If F ≤ G pointwise and x = lfp(F), both follow. Bottom also qualifies.
The inequalities survive a step by monotonicity. A stationary x is
pre-fixed, so leastness gives equality. Otherwise a strictly monotone
natural rank increases. With rank at most N, fuel exceeding N minus
the initial rank allows every strict step and one final test. The
executable iterator accepts a decidable representation with injective
decoding and a step implementing G. It does not evaluate the semantic
least solution or the rank. Each step can return work counters of the
caller's choice with zero and addition. Convergence depends only on the
answer.

[The synchronous implementation](../../Applications/Incremental/Reach/Scan.lean)
uses Boolean vectors and set cardinality bounded by n. Start with n+1
rounds of fuel. Each round clears a result vector, marks s and examines
the adjacency lists for vertices marked in the **old** vector. The
`round_cost` theorem gives exactly one row per old mark and as many
successor entries as their combined lengths. A newly reached vertex
waits for the next round. Equality can stop early.
A seed below the answer alone would not justify subtracting its size from
the strict-step budget. On 0→1→2 the seed {2} gives {0}, then {0,1},
then the answer. A fixed point alone can also be too large.

## What permits a frontier?

For insertion of u→v, let R be the old reachable set. Old paths survive.
By closure, the only possible member of G(R) outside R is v, precisely
when u belongs to R and v does not. For any additional marks D, successors
of R ∪ D are the union of successors of R and of D. Thus new consequences
after the seed come from the added vertices. Monotonicity by itself would
permit a rule that fires only when two inputs are present together.

[The stack](../../Applications/Incremental/Reach/Stack.lean) supplies a
schedule. It uses a directory of successor lists and marks a vertex
before pushing it. The source stays marked, every mark has a path, every
pending vertex is marked, and each marked vertex outside the stack has
all its successors marked. Popping and processing one row restores these
conditions. An empty stack therefore witnesses closure. Each push trades
one unmarked vertex for one pending entry. Consequently the number of
unmarked vertices plus the stack length drops by one per pop even
when no new vertex is found. Fuel n suffices. This progress argument
differs from counting strict increases of F.

[The visit proof](../../Applications/Incremental/Reach/Visits.lean) gives
an exact insertion result. Every newly reached vertex occurs among the
pops. The pop count equals the increase in marked cardinality. Hence there
are no duplicates or old vertices among the expansions. The edge counter
is the sum of the expanded row lengths. The proof's visit list and sets
stay out of execution.

[Four strategies](../../Applications/Incremental/Reach/History.lean) use
one graph update and publish replacement mark vectors. Two scan, from
bottom or from retained marks on insertion. Two use the stack, from
scratch or seeded on insertion. All restart after deletion. Initialization
and every repair keep the exact edited graph and marks agreeing with
paths. [Stateful composition laws](../../Applications/Incremental/Stateful.lean)
supply the boundary contract and [replay](../../Applications/Incremental/Pass.lean)
lifts it to arbitrary prefixes. The proof decodes the edited rows to
relational edge assignments. No equality of discovery orders is needed.
[Weighted search transport](incremental-search-transport.md) instead
preserves a cost to a goal and can require positive weights, heuristic
consistency or ordered enumeration for its stronger conclusions.

## Deletion and retained information

Delete 0→1 from 0→1→2→1. All three old marks still solve the new
equation because 1 and 2 support each other. The least solution is {0}.
If 0→2 also exists, both vertices still have paths.
[The controls](../../Examples/Reachability.lean) check both cases and
the failure of a warm start in the first one.

`unchanged_delete` proves an exact criterion. The answer stays equal iff
the edge was absent, its tail was unreachable, or its head still has a
source path after deletion. For a present edge out of a reachable tail,
the last case is necessary. It suffices because each old path either
ends with a surviving edge extending an inductively recovered path, or
ends at the head with that alternate path. A surviving rooted discovery
tree could certify a cheap case. Obtaining this evidence, or finding
which descendants have paths entering from outside a detached subtree,
would incur additional work. This comparison pays for a restart.

Conversely, inserting 1→2 while 1 is unreachable leaves today's answer
unchanged. Inserting 0→1 later exposes the edge. More generally
[`answers_eq_iff`](../../Applications/Incremental/Reach/Distinctions.lean)
proves that self-loops and edges entering s are exactly the edges one can
forget under arbitrary assignments and full-set observation. To test u→v
with v distinct from u and s, clear every other incoming edge to v and
insert s→u. Reachability of v reads the retained bit. Conversely the
irrelevant edges add no necessary path and common assignments preserve
agreement elsewhere. This distinguishes (n−1)² independent bits in the
worst case without external graph access. The result gives no preferred
storage layout.

[Alvarez Picallo et al., Theorem 43](https://arxiv.org/pdf/1811.06069v2#page=19)
differentiate least selection under continuous change and functional
change actions, differentiability and continuity of the evaluation
derivative in the base and its change. Their derivative can itself require
solving a fixed point over changes. The insertion argument here uses
order and strict finite progress, then distributivity for the frontier.
[Hu, Motik and Horrocks, §4](https://arxiv.org/pdf/1711.03987v2#page=5)
maintain separate recursive and nonrecursive derivation counts in DRed
with counting. Recursive support can be cyclic. They use it after
overdeletion for rederivation. A single positive count of marked
predecessors would keep the disconnected cycle. Testing that alternative
would require charging maintenance of compatible counts, propagation and
rederivation on the same deletion histories.

## Replay and tariff

In the [development shell](../../README.md#development-environment) run
`lake build Examples.ReachWork`, then pass this to `lake env lean --stdin`.

```lean
import Examples.ReachWork
#eval Examples.ReachWork.display
```

[The comparison](../../Examples/ReachWork.lean) checks equality at
initialization and every command. The first line covers all 512 graphs on
three vertices and all 18 single assignments to each, including loops.
The oracle reads the nine input bits in row order and overrides the selected
bit directly. It checks paths of length zero, one or two without using the
adjacency lists or their update function.
Removing repetitions from any witnessing path suffices on three vertices.
This additional check is outside the tariffs.
Subsequent rows show the graph and directory costs,
the four cumulative counter vectors, then four cumulative estimated costs.
The order is fresh scan, warm scan, fresh stack, retained stack.

```text
single edits 9216
hidden [3, 0, 2, 0, 0, 0, 2, 9, 18] [[8, 8, 5, 0, 3], [6, 8, 5, 0, 1], [0, 5, 2, 3, 3], [0, 3, 1, 4, 1]] [182, 144, 63, 48]
cycle [3, 3, 1, 0, 3, 1, 0, 15, 12] [[6, 7, 6, 0, 2], [6, 7, 6, 0, 2], [0, 4, 3, 2, 2], [0, 4, 3, 2, 2]] [148, 148, 57, 57]
other [3, 4, 1, 1, 4, 2, 1, 21, 12] [[7, 10, 12, 0, 2], [7, 10, 12, 0, 2], [0, 6, 7, 2, 2], [0, 6, 7, 2, 2]] [185, 185, 79, 79]
repeat [3, 3, 4, 0, 3, 2, 1, 23, 30] [[16, 20, 18, 0, 5], [12, 17, 15, 0, 3], [0, 11, 9, 5, 5], [0, 7, 5, 7, 3]] [380, 301, 135, 107]
isolated [32, 0, 30, 0, 0, 0, 30, 122, 1984] [[62, 31, 0, 0, 31], [32, 31, 0, 0, 1], [0, 31, 0, 31, 31], [0, 1, 0, 31, 1]] [13111, 7321, 3253, 2173]
row [32, 30, 1, 435, 30, 30, 1, 590, 128] [[4, 2, 0, 0, 2], [3, 2, 0, 0, 1], [0, 2, 0, 2, 2], [0, 1, 0, 2, 1]] [1428, 1235, 792, 756]
chain [32, 30, 1, 0, 30, 0, 1, 125, 128] [[35, 529, 527, 0, 2], [34, 529, 527, 0, 1], [0, 33, 31, 2, 2], [0, 32, 30, 3, 1]] [7535, 7342, 513, 476]
star [32, 30, 1, 435, 30, 0, 1, 560, 128] [[6, 36, 63, 0, 2], [5, 36, 63, 0, 1], [0, 33, 31, 2, 2], [0, 32, 30, 3, 1]] [1880, 1687, 948, 911]
redundant [32, 31, 10, 0, 31, 10, 0, 155, 704] [[363, 5808, 5797, 0, 11], [43, 848, 837, 0, 1], [0, 352, 341, 11, 11], [0, 32, 31, 21, 1]] [77056, 10336, 3312, 1102]
cut [32, 31, 1, 0, 31, 1, 0, 128, 128] [[35, 529, 527, 0, 2], [35, 529, 527, 0, 2], [0, 33, 31, 2, 2], [0, 33, 31, 2, 2]] [7538, 7538, 516, 516]
```

The first vector gives n, setup assignments, edits, setup row cells
examined and constructed, edit cells examined and constructed, total
directory work and output. Each strategy starts with n empty row heads.
Charge two directory operations per assignment for lookup and replacement,
plus one per cell examined and one per logical list cell constructed.
Insertion searches to a match or end, prepending only on absence.
Deletion filters the whole row. Lists stay duplicate-free from this
initialization. Charge 2n per observation for reading and delivering all
bits. Returning only a vector handle would have constant delivery cost.

Each strategy vector gives rounds T, row accesses A, examined successor
entries E, seed mark probes P and fresh mark initializations Z. Add
directory work and output to these charges.

* Scan pays nZ + (5n+1)T + A + 2E. Each round allows n positions
  constructed and read back, n mark reads, n blank writes, n comparison
  cells and one source write. Each successor is read and marked.
* Stack pays nZ + P + 4A + 2E. Every expanded vertex accounts for one
  mark write, push, pop and directory lookup. Each successor is read
  and tested. A restart probes the source flag before pushing. Insertion
  checks the tail and, if reachable, the head.

These estimates apply a logical tariff to the run counters, allowing a
full equality scan even on early exit. The separate replay for directory
accounting, equality checks across strategies and benchmark output logs
are instrumentation. Loop control, scalar counters, final empty-stack
tests and allocation overhead are excluded. Keys and vector access cost
one logical operation. There is no measured latency claim.

The first four rows exercise the hidden edge, the two cycles and repeated
operations. Isolated adds 30 edges along a chain disconnected from s.
Row inserts an absent destination in an unreachable row of length 30.
The retained stack expands no new vertex there but adjacency maintenance
still examines 30 cells. Chain and star insert one bridge to 31 vertices.
Both require the same new stack expansions. Their preparation differs
by 435 row probes, and the chain requires many more synchronous rounds.
Redundant reinserts the first edge of a full chain ten times. Cut removes
that edge. Deletion ties within each schedule because both restart.

Both members of each pair use the same setup. Under this tariff, the
retained stack wins on **every insertion**, including a redundant one.
For r previously reachable vertices, [`insertion_saves`](../../Applications/Incremental/Reach/Visits.lean)
proves a saving of at least n + 4r − 1 events. Both routes use the same
updated graph. The fresh stack visits every reachable vertex. Each
vertex expanded from the seed appears in that traversal, and the seeded
traversal has no duplicates. Summing row lengths therefore charges no
more edge visits. Reuse avoids n blank writes and r expansions, with at
most one extra seed probe. The source alone gives r ≥ 1. Identical
directory and delivery charges cancel. A model charging physical copies
of the retained vector would require another comparison.

The fresh stack is a stronger baseline than changing both the traversal
and the reuse policy at once. On isolated edits, 1,984 of 2,173 retained
stack events are output. Changing the delivery contract would materially
affect that comparison.

All routes retain n row heads, the successor cells and n marks. Scanning
also uses fresh marks, vertex enumeration and a recursion stack for a row
and successive rounds. The pending stack has at most n entries. Auxiliary
recursion in the stack implementation can keep frames for a row and up to
n pops. Old and new row lists and vectors can coexist. A shared vector write
can copy n cells in addition to the logical write. Actual peak memory,
sharing, tail-call optimization and physical copy frequency are unmeasured.
