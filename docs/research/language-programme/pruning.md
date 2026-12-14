# Skip histories that cannot contribute

In [the block experiment](blocks.md) a loop could share calls to its
body and still receive 256 histories only to reject them all. We can
often decide much earlier. Two source passes run before the same
first-order lowering. Both assume pure Boolean inputs, finite programs
and an observer of ordered **successful** event words and answers.

## Work backwards through a binder

Give [prune](../../../experiments/expressions/histories/pruning/Backward.lean)
a pair of bits specifying which answers are wanted. It returns code
and another pair indicating which values of the newest input could
still yield any result. Older inputs are unconstrained. A missing bit
certifies impossibility. A present bit makes no promise.

For a sequence, visit the body first. Pass its input summary to the
producer as the demand on its output. If both bits of the body’s
support mask are absent, `Slice.follow` replaces the sequence by
failure. A body can reject every input and still have both bits
present, as the conflict example below shows. An emitter returns true, so a caller
asking only for false eliminates the emitter. Reading an input under
selective demand can introduce a branch with two leaves. A branch on
the newest slot selects one bit from each summary. Other branches
and ordered alternatives take their union.

[prune_run](../../../experiments/expressions/histories/pruning/Filtered.lean)
identifies execution with filtering the original list. Its sequence
case moves the filter through a join and skips prefix entries only
when the corresponding body list is empty. This keeps order, event
concatenation and repetitions, even if several successes are identical.

## A test independent of the producer

Suppose a body tests an older input and fails on false. The mask may
allow both producer results. [early](../../../experiments/expressions/histories/pruning/Early.lean)
moves this test outside the sequence, adjusting the address by one.
The producer occurs once, on the true arm. A test on the newest slot
stays inside. This pass recognizes just the indicated orientation and
literal failure. It is a single traversal.

[early_correct and early_size](../../../experiments/expressions/histories/pruning/PruneChecks.lean)
cover both passes together, either loop strategy, every event
interpretation, open input and arbitrary caller stack tail for the
packed target of #1000. No target operation was added.

The restriction on observations matters. A mark followed by failure
and immediate failure both have empty result lists. Under the
source execution that visits a body once per prefix success, only the
first executes the mark. Pruning maps it to the second. The proof
`no_readback` rules out recovering this observer from successes.
A target exposing attempted effects would need a different argument.

## Cost

Charge one visit per source node for demand analysis, even for a
discarded producer. Each visit inspects a constant number of tags
and mask bits and builds at most three nodes. The optional guard pass
visits the remaining tree once and preserves its node count. Counting
addresses as words, the working space is linear, including recursion
and temporary syntax. No assignment table is built. The checked
bounds are three times the source nodes after pruning and 63 times
the source nodes in packed storage, including sequencing and empty
program sites. These are structural counts. The execution bills below
include the expanded projection instructions.

The [families](../../../experiments/expressions/histories/pruning/Families.lean)
use a prefix with 2^d successful true results. Each carries one true
mark. The sparse case adds one false alternative, then accepts only
false and emits false. The gated case uses input zero for that extra
alternative and additionally requires input one. The delayed case
accepts the whole prefix precisely when input one is true.

The table uses body reuse and the full event observer. Each pair
compares original and pruned code. Only the delayed and conflict
rows also apply the guard pass. Input bits are in slot order.

| Case | Source nodes | Packed sites | Steps | Body entries | Scans | Joined cells | Output |
|---|---:|---:|---:|---:|---:|---:|---:|
| Reject 0 | 3 | 20 / 4 | 9 / 2 | 1 / 0 | 2 / 0 | 0 / 0 | 0 |
| Reject 4 | 19 | 184 / 4 | 294 / 2 | 31 / 0 | 107 / 0 | 64 / 0 | 0 |
| Reject 8 | 35 | 348 / 4 | 4854 / 2 | 511 / 0 | 1787 / 0 | 2048 / 0 | 0 |
| Reject 12 | 51 | 512 / 4 | 77814 / 2 | 8191 / 0 | 28667 / 0 | 49152 / 0 | 0 |
| Sparse 8 | 39 | 381 / 28 | 4878 / 15 | 512 / 1 | 2045 / 2 | 2049 / 1 | 1 |
| Gated 8, 00 | 41 | 387 / 44 | 4885 / 29 | 512 / 1 | 2045 / 2 | 2048 / 0 | 0 |
| Gated 8, 01 | 41 | 387 / 44 | 4885 / 29 | 512 / 1 | 2045 / 2 | 2049 / 1 | 1 |
| Gated 8, 10 or 11 | 41 | 387 / 44 | 4869 / 13 | 511 / 0 | 2045 / 0 | 2048 / 0 | 0 |
| All 8 | 33 | 332 / 332 | 4847 / 4847 | 510 / 510 | 1275 / 1275 | 2048 / 2048 | 256 |
| Delayed 8, 00 | 37 | 356 / 356 | 4862 / 9 | 511 / 0 | 1787 / 0 | 2048 / 0 | 0 |
| Delayed 8, 11 | 37 | 356 / 356 | 4862 / 4861 | 511 / 511 | 1787 / 1787 | 2304 / 2304 | 256 |
| Conflict 8 | 41 | 372 / 372 | 4870 / 4870 | 511 / 511 | 1787 / 1787 | 2048 / 2048 | 0 |

An initial environment takes one slot for rejection and all, two
otherwise. Each entry extends it by one pure singleton and a pair
sharing the old environment. Scans include left append visits and
both passes over prefixes. Joined cells count every result cons
constructed by sequencing. In these rows subtract the output count
to get intermediate joined cells. Delayed success additionally copies
256 left event cells. All other rows copy zero.

To account for other list allocations in a fully executed mixed
prefix, each of the 2^d leaves emits a singleton result and event.
Each of the 2^d − 1 internal choices makes two pure singleton lists
and copies one left cell on append. The outer extra alternative in
sparse and gated copies another 2^d left cells. A read borrows the
input list. After pruning sparse uses one pure singleton and one
emission. Gated builds that singleton only for a false first input
and emits only on 01. Rejection needs neither. Counts describe
logical constructions, excluding instrumentation, reference counting,
physical sharing within lists and allocator overhead.

The two-step rejection and nine-step delayed rejection hold at every
depth. For a limit, [conflict](../../../experiments/expressions/histories/pruning/Correlated.lean)
tests the same older input twice and succeeds only if it changed.
Both passes leave the entire program intact. The checked prefix length
is still 2^d and the final answer is always empty. This refutes an
output-sensitive polynomial bound for this strategy on these programs.
It leaves room for an analysis that remembers test outcomes.

## Replay

In the project shell run

```bash
bash experiments/expressions/histories/pruning/replay.sh
```

After the block replay, each measurement reports nodes, packed sites,
results, steps, primitive calls, body entries, scans, joined cells and
copied left event cells. The paired measurements include delayed before
moving the test. The last three lines give both delayed inputs after the
move and the unchanged conflict.
