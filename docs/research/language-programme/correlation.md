# Remember tests of pure slots

[Issue #1007](https://github.com/VladimirMarko/conaled/issues/1007)
starts with a failure of [demand analysis](pruning.md). A producer
generates 2^d successes. Its continuation succeeds only if the same
older input tests both true and false. Each arm looks possible in
isolation. The answer is empty.

Try a local rewrite first. In an arm of a branch on i, select the
corresponding arm of an immediately nested test on i. This suffices
on the original example. If a binder separates the tests, the rewrite
misses the conflict. A stack of earlier observations catches both,
at a cost that can grow quadratically on independent tests. Keep the
two strategies optional. Neither requires a language feature.

## What survives

[The pass](../../../experiments/expressions/histories/correlation/Facts.lean)
starts with no facts. On an unknown test, compile the two existing
arms with opposite facts. On a known test, compile only the selected
arm. A fact is valid when lookup returning a bit implies that the
current input has that value. Distinct slots may hold equal values.

* The adjacent strategy keeps just the enclosing branch and forgets
  it on entering an alternative or sequence.
* The path strategy shares a tail of earlier tests. At a sequence
  the producer sees the original facts. A binder frame marks slot
  zero unknown in the body. Looking up slot i+1 through that frame
  continues at i. No facts flow between alternative arms.

`simplify_spec` proves agreement on the ordered list of successful
(event word, answer) pairs for every event interpretation, including
duplicates. It also proves agreement on attempted marks as recorded by
[`executed`](../../../experiments/expressions/histories/pruning/PruneChecks.lean).
In a sequence this second observer needs the original successful
prefix to decide which bodies to visit. Tests of a slot are pure and
silent here. The [guard observation study](guards.md) also considers
clients counting the questions themselves. Selecting a known arm can
erase one such question.

[The combined pipeline](../../../experiments/expressions/histories/correlation/GuardCost.lean)
then prunes by demand and moves an early test. `reduce_correct` proves
the successful history equation for both loop modes on the packed
machine with arbitrary open inputs and caller stack tails. Already at
depth zero the original conflict attempts a mark and the combined
pipeline attempts none. A client observing attempts cannot use that
second guarantee to justify the transformation.

[Slot substitution](../../../experiments/expressions/histories/correlation/Correlation.lean)
lifts an arbitrary index map through binders and commutes with evaluation
by precomposition. In `twoSlots` each outer arm can succeed or fail after
a binder. Inputs 00 and 11 fail, 01 emits false, 10 emits true. Shifting
both indices keeps them distinct. Identifying them makes both successful
paths unreachable. The pass can exploit this after substitution.

## Costs and limits

[Charge](../../../experiments/expressions/histories/correlation/Charge.lean)
one unit per node and one per available fact or binder frame at a
branch. This budgets even skipped arms and the entire lookup chain
even on a hit. With constant size addresses and shared tails, extending
the facts costs constant work per edge. On N nodes the adjacent budget
is at most 2N and the path budget at most N(N+1). The pass constructs
at most N residual nodes and at most two frames per visited internal
node, with stack depth bounded by N. No assignment table or decision
diagram is built. There are no new slots. With n initial slots, indices
fit in ceil(log₂(n+N+1)) bits, also a bound on bits inspected for one
comparison. Explicit unary expansion of a slot i takes i+1 projections.

The two later source passes still take linear visits and together leave
at most 3N nodes. Packed lowering needs at most 63N sites, including one site per
address operand regardless of its bit width. The expanded site bound from [blocks](blocks.md) is 21M plus
the sum of output indices for M residual nodes. These counts exclude
host type representation and instrumentation.

[At depth d](../../../experiments/expressions/histories/correlation/Scale.lean)
the conflict costs 4d+11 adjacent or 4d+14 path units. Both pipelines
produce immediate failure, four packed sites and two executed steps
for every d. Insert a pure binder between the tests and the adjacent
pipeline still runs the entire mixed producer. Its result length is
2^d by `mixed_length`. The path pipeline again produces failure.
Conversely k distinct consecutive guards leave the tree unchanged
under the path pass. Every lookup misses. The exact budget is
1+k(k+3)/2 versus 3k for adjacent when k is positive.

An open limit is transferring facts between slots. In `aliasConflict`
a read copies an older bit into a new slot and the body requires them
to differ. `alias_limit` proves an empty answer and a retained 2^d
prefix even for the path strategy. `inline_read` gives a separate
repair for a singleton read by substituting that slot, and
`alias_inline` recovers the original conflict. The measured pipelines
omit this rewrite. Replacing two identical reads in an ordered choice
by a single read would change multiplicity.

## Measurements

[Replay cases](../../../experiments/expressions/histories/correlation/GuardCases.lean)
use depth eight or 32 independent guards and the remembering loop.
The first pair gives source nodes and the sum of the numeric indices.
The next pair gives adjacent and path budgets. Triples give the
previous pipeline, adjacent and path results in that order. A single
number denotes agreement across all three.

| Case | Nodes, indices | Budget | Packed sites | Steps | Body calls | Scans | Joined cells | Results |
|---|---|---|---|---|---|---|---|---|
| Conflict | 41, 6 | 43 / 46 | 372 / 4 / 4 | 4870 / 2 / 2 | 511 / 0 / 0 | 1787 / 0 / 0 | 2048 / 0 / 0 | 0 |
| Intervening binder | 45, 8 | 45 / 52 | 404 / 404 / 4 | 4870 / 4870 / 2 | 511 / 511 / 0 | 1787 / 1787 / 0 | 2048 / 2048 / 0 | 0 |
| Copied value | 43, 8 | 45 / 51 | 386 | 4877 | 512 | 1789 | 2048 | 0 |
| Mixed | 33, 0 | 33 / 33 | 332 | 4847 | 510 | 1275 | 2048 | 256 |
| Delayed 00 | 37, 2 | 37 / 38 | 356 | 9 | 0 | 0 | 0 | 0 |
| Delayed 11 | 37, 2 | 37 / 38 | 356 | 4861 | 511 | 1787 | 2304 | 256 |
| Gated 00 | 41, 2 | 42 / 44 | 44 | 29 | 1 | 2 | 0 | 0 |
| Gated 01 | 41, 2 | 42 / 44 | 44 | 29 | 1 | 2 | 1 | 1 |
| Gated 10 | 41, 2 | 42 / 44 | 44 | 13 | 0 | 0 | 0 | 0 |
| Gated 11 | 41, 2 | 42 / 44 | 44 | 13 | 0 | 0 | 0 | 0 |
| Independent, all true | 65, 496 | 96 / 561 | 260 | 690 | 0 | 0 | 0 | 1 |
| Independent, all false | 65, 496 | 96 / 561 | 260 | 8 | 0 | 0 | 0 | 0 |

Scans include prefix passes and left append visits. Joined cells count
all results built by sequencing. The complete mixed prefix allocates
256 leaf results and event singletons, 510 pure singleton results
and 255 left copies on append in addition to its joins. Delayed 11
copies 256 left event cells. All other rows copy none. Independent
guards allocate no intermediate histories. These are logical counts
with the same conventions as [pruning](pruning.md#cost).

## Constructing a deep slot

The initial 32-guard run stalled even though the first false guard takes
eight steps. The interpreter builds code for both arms before running
the expanded program. A smaller probe with 22 guards took about 6.6 s
even on immediate rejection. I isolated the delay by timing construction
of the retaining program for just the oldest slot, including counting
its instructions. [Direct matching on depth and index](../../../experiments/expressions/histories/compiler/OpenRuns.lean)
replaces recursion returning a function built with `Fin.cases`.
[`slot_previous` and `retain_previous`](../../../experiments/expressions/histories/correlation/SlotComparison.lean)
prove exact equality with the previous variable and instruction sequence
at every valid address and stack tail. The same ordinary compiler and
target run all cases.

One [interpreted trial](../../../experiments/expressions/histories/correlation/Timing.lean)
on Captiva with Lean 4.35 took 506, 6193, 72614 and 316663 microseconds
at indices 8, 12, 16 and 18 with the earlier definition, and 44, 44,
58 and 69 microseconds respectively with direct matching. Each pair
constructed i+5 instructions. The replay prints timings without imposing a threshold. They do not determine the cause inside Lean
or the cost of native execution.

## Replay

Run `bash experiments/expressions/histories/correlation/replay.sh`
from the project root in the development shell. It includes the
previous replay. Each new measurement starts with the four source
and budget numbers, followed by the three [pruning rows](pruning.md#replay).
The final four lines compare slot construction with variable timings.
