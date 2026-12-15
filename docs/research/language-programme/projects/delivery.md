# Delivering authored streams at runtime

The [mutual delays](guarded.md) now have executable entries.
Each entry provides the requested ordered pairs, including the initial
pair at index zero. It proves the same all-length formula as its
[direct coalgebra](codata.md). For repeated absolute requests, retaining
a prefix can avoid evaluating old coefficients. Scanning that prefix to
find its length can cost more than the work saved.

## Replay

From the repository root in the project shell run

```sh
bash experiments/expressions/delivery/replay.sh
```

The script prints an evidence directory. It checks each fixed project
through a [session](session.md) on the same twelve requests as the
coalgebra trial, including four invalid calls, and through a separate
ordinary CLI run at length 17. Each session reply is compared to ordinary
Lean. The shared checking code also compares values with the original
arithmetic specification. No installation changes mid-session. The
session shares code. The workload below separately shares computed data.

[Generate](../../../../experiments/expressions/delivery/Generate.forms)
and [Grow](../../../../experiments/expressions/delivery/Grow.forms)
each use 20 lines including their imports. Both import the author's
syntax, guard, solution agreement, initial value and specification,
then define the execution, proposition and proof. The
[ordinary version](../../../../experiments/expressions/delivery/Ordinary.lean)
takes 20 lines together plus two two-line launchers. The projects use
two six-line selection files. One implementer worked on both with
the earlier task and change known. Each route adds four declarations per
recurrence including the proof and entry. The same repository sources,
documentation, prior design assessments, project tools and Lean 4.35.0
diagnostics were available. No separate resource limit was set. Author
model and configuration were unrecorded. The comparison measures the last
adapter step. It excludes the preceding definition and library work.

## What reaches execution

[Delivery](../../../../experiments/expressions/delivery/Delivery.lean)
uses the existing [execution target](../../../../SquareKit/GuardedStreamExecution.lean).
The local realization law states how every primitive acts. Here a unary
function acts at the requested coordinate, a reference supplies that
coordinate and each binary function combines two available values.
Constants are values. Parameters are empty. The proof composes
`compiled_eval` and `eval_realizes` to identify compiled interpretation
with the source meaning. Actual execution uses `Execution.step`, which
calls the same evaluator, reading an earlier coefficient from a list.
No compiler traversal needs to run per request to construct function
code. These are pure equations. Running requires executable, terminating
implementations of all reached functions, data and references as well
as resources for the request. The pair bodies contain no references.
Arbitrary stored Lean functions need not be executable. The proofs
do not verify the host evaluator, IO or generated machine code.

The guard lets that evaluator use a history and arbitrary fallback in
place of the entire mathematical stream. Given any agreeing history of
length m, `resume` proves delivery of the next n coefficients in n
transitions and an agreeing history of length m+n. The fixed point is
identified by the author's earlier proof. For a new absolute request n,
`request` extends by n−m in natural numbers and returns the first n
values. The final history has length max(m,n). This conclusion includes
repeated, decreasing and empty requests. It concerns completed outputs.
[#1162](https://github.com/VladimirMarko/conaled/issues/1162) covers
interruption inside a search.

[Installed checks](../../../../experiments/expressions/delivery/ProgressChecks.lean)
verify both routes and specialize the resumption proof to exponential
growth. Without the delay the evaluator reads the fallback and produces
(1,1) twice at length two. It still delivers every finite length. A
filter rejecting every value can satisfy a conditional first-answer
theorem vacuously. It is unproductive. The original generator also gives
no answer at zero fuel but succeeds at fuel one.

## Source cost contract

[Accounting](../../../../experiments/expressions/delivery/Accounting.lean)
uses the [measured sequencing](../../../../Applications/Resources/Measured.lean)
of the [existing history experiment](../../../../Applications/GuardedStreams/Measured.lean).
That client specializes its heap and primitives to three lists of naturals.
Here the measured evaluator handles pair-valued bodies. List operations
charge the lengths inspected or constructed at their call sites. The five
fields printed for each strategy count the following.

1. Setups initialize a service state once per request for fresh runs and
   once per workload for retention, even for an empty workload.
2. Visits count evaluated syntax nodes. Delay at zero skips its child.
3. Calls count one direct transition, or one constant selection, unary,
   binary or reference operation in the body. Recursive reads count under
   visits and list work. Operations have unit price including arithmetic.
4. Reads count history and answer list cells inspected for length, indexing,
   append and prefix copying.
5. Allocations count history and answer list cells built, including the
   appended singleton and each copied prefix cell.

The tariff excludes elaboration, the common fixed program, runtime
accounting itself, request and outer report lists, pairs as separate
allocations, rendering, integer bit costs and physical sharing or GC.
Measured loops bind a step once before taking its projections. Erasure
proves equality of values with the original functions, which can mention
a step more than once. Counts refer to those measured loops alone.

[Costs](../../../../experiments/expressions/delivery/Costs.lean)
proves that all three strategies return the installed answers on any
workload. It also proves the exact retained length and charges for the
first and subsequent history ticks. The direct machine restarts with
one pair. The fresh guarded service builds a history per request and
constructs the answer as it unfolds. Retention keeps the longest history
and copies each requested prefix. Between requests the first two keep
no computed list cells. Live service state excludes answers held by callers.

For a nonempty history of length k, one tick reads k cells for length,
k for the previous value and k for append. It constructs k+1 cells.
The first tick reads none and builds one. The retained service also
scans the current history to calculate the deficit and reads and copies
n cells to deliver n outputs. [Independent sums](../../../../experiments/expressions/delivery/check_costs.py)
check every column against the [running programs](../../../../experiments/expressions/delivery/Workloads.lean).
The first tuple is request count, total requested and final retained
length. Then come direct, fresh and retained costs for the changed pair.

| Requests | Fresh reads | Retained reads | Fresh cells built | Retained cells built |
|---|---:|---:|---:|---:|
| Empty or zero only | 0 | 0 | 0 | 0 |
| 4, 4 | 36 | 30 | 28 | 18 |
| 4, 1, 0, 6 | 63 | 68 | 43 | 32 |
| 64, 1 | 6048 | 6177 | 2146 | 2145 |
| Sixteen requests for 64 | 96768 | 8032 | 34304 | 3104 |
| 0 through 64 | 131040 | 10144 | 47840 | 4160 |

Direct execution reads no history and builds one result cell per
requested coefficient. For sixteen requests of length 64 it performs
1024 transitions. Fresh evaluation calls 1024 primitives and retention
calls 64, with 3040 and 190 syntax visits respectively. Primitive
and transition costs need not coincide. The direct update has already
encoded a compact schedule. Deriving such a schedule from the syntax
while preserving the request contract would remove a real obligation.

A runtime probe trying to compare and print an inferred list of generated
states failed to find instances. A typed local binding repaired both uses
(see [the casebook](../../dependent-elaboration-cases.md)).
Specializing equalities before composing them also avoided failed rewriting
across state aliases in the cost proofs. No additional mathematical
hypothesis was required.
