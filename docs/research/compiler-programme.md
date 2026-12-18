# What should the categorical compiler calculate?

The most useful unit of reuse in [the operational programme](https://github.com/VladimirMarko/conaled/issues/1335)
is a **local law with a checked way to use it**. Give an ordinary function to
the caller who already has a program. Let another caller ask which data can be
discarded, where a translation fails or which implementation meets two demands
at once. In the checked fragments those questions often use the same proof.
They can require different evidence.

This is the adoption decision for #900 and the
[mathematical coverage review](https://github.com/VladimirMarko/conaled/issues/1360)
through #1371. The linked studies give the source, negative controls, costs
and replay instructions. The experiments have separate entry points. There
is no single frontend supporting the union of their requests.

## A decision an author can make

Suppose we want to filter two sequences of pairs and zip the surviving sums.
Can the machine retain just each sum? Start with the ordinary typed
[pull implementation](language-programme/projects/typedpull.md) (#1206).
Keep its producer states and any pending left sample. There is already a
working translation for the supported description with the supplied body
operations. No search for a smaller state is necessary.

For the simultaneous update (x,y) ↦ (y,x+1), the crucial proof is short.

    y + next(x) = next(y + x) = next(x + y)

[One proof tree](stream-settings.md) (#1339) uses the advance law and
exchange of summands. Interpret it with naturals, then with residues modulo
six. Supplying operations and proofs explicitly takes four fields. The
additive library can fill the laws from a commutative additive semigroup
and an increment, at the cost of assuming more structure than the proof
uses. To compare the resulting runs we still need the map preserving the
two operations. This square pastes with the calculation for the compiled
sum. It compares results while each stack execution keeps its own tail.
The cast identifies zero and six. Tests for divisibility by two and three
survive, a threshold distinguishing those totals fails.

The display still needs its own gate proof and simulation of both scheduler
branches. We reused one object derivation and one scalar stack proof. The
whole scheduler was never automatically translated to modular arithmetic.
In the file trial the run, cost and explanation modes loaded just the
request module among the six new modules. Deriving the proof or running
the successful alternative loaded three more. The experiment measured import
boundaries. It established no elapsed-time saving.

Now ask for the state at six pulls. The first pair has arrived and the
machine is holding 2. The proof for a display must also account for that
pending value. Even when the projection works, a customer who needs the
original checkpoint can rule it out. Change the update to (y+1,2x+1).
The equal sums at (0,1) and (1,0) become 3 and 4. No operation **on the
sum alone for all states** can implement that advance. Keep the ordinary
left producer and reuse the unaffected right proof. The counterexample
leaves reachable subsets and other statistics open.

An independent author then supplied a [weighted affine rule](library-choice.md)
(#1370) for a different project, through a 50-line import with the compiler
frozen. Coefficient and bias checks discharge the new local obligation.
The same reduction interface handles arbitrary cuts. The seed and thirteen
ticks cost 1,565 instructions against 1,814, excluding installation. The second
author had a known signature. The unrelated Boolean circuit extension
also used an explicit import, with different mathematics and glue.

**Adopt** typed library arguments and optional discovery of applicable
laws. Keep the ordinary entry usable without those imports. Save the
actual instantiation when a caller wants to inspect or pin it. Defer
a common registry until multiple extensions need the same registration
and replacement semantics.

## How to enter an unfinished calculation

1. **Start with a claim.** Check that the domain has the intended examples,
   that every promised input admits an answer, and that every permitted
   answer passes independent requirements. The [word and stream checks](specification-checks.md)
   (#1338) separate these obligations from uniqueness and effective choice.
   Silence meets conditional accuracy. Add productivity to obtain every
   promised prefix. The CLI checks specific fixtures. The author still
   decides which claims express the intended use.
2. **Start with code.** The [word compiler](language-programme/projects/words.md)
   (#1336) compiles both submitted orders faithfully. Only cab satisfies the
   independent assertion. For c followed by a then b, carry gives
   `carry c (carry a b)`, while roll gives `roll (roll b a) c`. The provider
   proves one projection equation. The compiler supplies both wirings and
   derives the tree and summary-stack proof, including arbitrary tails.
   A single window can hide the mistake. Without an assertion report the
   calculated order. Keep the direct two appends available.
3. **Start in the middle.** The [packet experiment](intermediate-search.md)
   (#1337) joins a word route to a count route. A target cap can force
   reconsideration of an earlier choice. Save partial terms and recompute
   their goals on reopening. The edited automatic proposal tried ten
   unsuccessful word candidates, or 28 without the outer pattern. Its
   emitted Lean source occupied 267 bytes in either case. Six successful
   submissions checked without the proposer. These measurements cover a
   small typed grammar and a supplied query implementation. A budget
   cutoff returns unknown. A collision rules out only factorizations
   through that projection.
4. **Start with a disagreement.** [Explain the selected use](checked-explanations.md)
   (#1346) by provider, instantiated law and arguments. Offer a separating
   input, missing premise or smaller disputed gate when available. An
   inner difference can disappear downstream. There may be two repairs.
   Keep the checkable derivation behind a short answer. The Python presenter
   is trusted. All three repair contexts succeeded on their first submission,
   so the trial establishes no advantage for the extra explanation.

The effective path translates accepted descriptions by the supplied rules.
Search can fail, time out or return several good terms. Checking a term need
not rerun search. It can still require elaboration, replay of dependencies
and proof checking. None of these statements decides whether an arbitrary
specification has a computable solution.

## Which evidence must travel together?

| Question | Checked boundary and decision |
|---|---|
| May we erase, repeat or swap work? | [#1362 and #1367](observation-requirements.md) separate value wiring from forcing a producer. With a fixed deterministic partial oracle, suppressing a producer whose value is ignored preserves completed answers in one direction. For a completing consumer, the converse needs producer completion. For two independent completed calls and a completing continuation receiving the original argument order, call counts permit exchanging the calls where ordered logs can forbid it. Recompute requirements after substitution. An ordered evaluator can consume abc once even when the Cartesian lowering emits a copy. Direct successor takes one relative syntax token and skips site analysis. The normalized first projection takes five tokens. A failed wiring test applies to the stated ports only. |
| Can a guard actually run? | [#1361](effective-decisions.md) requires a realizer that stops and answers correctly on every valid name. Effective input maps compose. Reflection can use an effective truth-preserving return. Erasure defeats it. For halting at zero we have verification and positive semidecision. An oracle supplies a decision unavailable to ordinary computation. Keep a logical proposition usable without an executable guard. |
| What follows from changing the model? | In [#1365](execution-choices.md), two substitutions preserve the partial result while external calls change from one to two to zero. Separate the model, the strategy, the inference direction and the run observation. Forward arrivals and backward requirements compose through an actual intermediate witness. Universal safety with no completed runs leaves progress open. |
| Which alternative meets the whole request? | [#1368](joint-choices.md) finds three compatible rows among six pairs. A locally dominated producer survives a checkpoint pin. No row meets both the one-token and zero-call limits. On the pull example no submitted first tick both preserves the full checkpoint and fits 91 instructions. At 105 a rich control works. Retain alternatives until hard constraints on one realization have been checked, then rank by the supplied prices. |
| Can two independent capabilities compose? | [#1369](independent-composition.md) attaches the instruction charge to the same stack program that returns the old value and change. Multiplication cannot in general use deltas alone. Retaining a fixed factor suffices for first-factor edits. The interval and cleanup client needs only point enclosure. The coordinator specified the arithmetic, stack and tariff requirements. A separate integrator supplied the first adapter. The coordinator wrote the concrete clients and ran the interval combination. Both left frozen implementations unchanged. |

Use [relation transport](../../SquareKit/RelationTransport.lean) to characterize
possible outputs and sufficient preconditions where its judgments fit.
Use [evidence transport](../../SquareKit/RelationEvidence.lean) when the
middle choice matters to subsequent code. Pulling a requirement back neither
reflects arbitrary truth nor computes an inhabitant. A simulation can justify
a one-way refinement even when the result relation has many answers.

## When is an optimization worth buying?

The library supplies legal transformations and their observation laws.
The caller supplies the workload or bound, target prices, capacity and
the meaning of failure. Keep planning, translation, setup, execution,
retention and reporting charges visible separately. A cap on payloads
does not bound host allocation.

* [Pivot reduction](finite-sharing.md) (#1324) exposed the gap between a
  shared function and a shared application. [Native lookup](lookup-sharing.md)
  (#1352) found 24 producer entries for three reads of one row through
  a projected function and eight with a vector or closure capturing the
  vector. A closure capturing the seed returned to 24. This is a Lean
  4.35.0 measurement. With an opaque backend, keep the value proof and
  leave native sharing unknown.
* [Batch selection](sharing-policy.md) (#1342) predicts sparse misses from
  keys. Replaying keys, comparing alternatives and then executing the
  selected pivot plan cost 235 against 128 for direct execution. On
  alternating stencil reads the corresponding comparison was 163 against
  384. These are interpreted prices. Require effective enumeration for a
  full table and the right to reuse results. Independent state changes
  and first failure can make the transformation invalid.
* [Bounded staging](bounded-staging.md) (#1343) checks saved recipes before
  running search. A silent extra pull changes a continuation. Limit
  unfolding and code size, then keep the ordinary driver when the search
  budget runs out. For the table example, direct code costs 23 against
  117 for one read. At 32 cheap reads the table costs 148 against 364.
  Of the 148, emission costs 28, initialization 88 and reads 32. Ordinary
  translation costs 12 and reads 352. These totals exclude proposal
  selection. At one unit per inspection, full search adds four and replay
  adds one. Direct compilation pays neither. Raising lookup cost reverses
  the decision. Separate rejection, search timeout and runtime divergence.
* [Reachability](retained-reach.md) (#1344) shows why legal future edits
  belong in the specification. With only insertions, one edge from the
  source suffices to separate distinguishable graphs. Finding it can take
  the last row. Deletion defeats that quotient, including when a cycle
  loses outside support. The checked shortcut saves 1,603 events for
  redundant fan edges and loses 72 for eight indirect cuts. The programmer
  chose the repair rule and fallback. Ordinary traversal remains useful.

The price systems above have different units. None is a comparison of
wall times across studies. Keep the ordinary compiler independent of
enumeration and measurement. Optional planning earns its cost only over
the lifetime of a particular use.

Three related results arrived during the programme. The
[adaptive scan](finite-sharing.md#choosing-during-a-scan) (#1403) reuses the
known zero prefix and first nonzero value. [Tuple selection](tuple-cases.md)
(#1405) traced excessive interpreted work to eager evaluation of the
predecessor. [Slot visits](../../Examples/SlotVisits.lean) (#1407) check
the direct selection repair. Two follow-ups remain under #1335. #1429
asks how much work remains in lifting substitutions under binders. #1439
asks when unique ownership and legal update order permit in-place reuse.
Neither is discharged by a source-level count or a correct value alone.

## From a finite request to a running system

| Stronger request | Extra evidence and limit |
|---|---|
| An entire behavior | [#1340](clock-observations.md) keeps a standalone finite word client. A step square supports execution and, with finality, equality by uniqueness for the branching service. Observing only pulls hides a change on close. Finite prefix agreement survives a change of setting that loses the global lift. Offer coinduction where licensed, bounded execution for bounded requests, and refuse an unsupported whole-behavior claim. |
| Resume after arbitrary cuts | [#1341](pull-driver.md) checks the generated driver against the pull reference and tests another interpreter. With budgets 6, 0, 1, 25 the resumed seed and body cost 2,877 instructions versus 4,662 for cold prefixes. Dispatch is extra. Separate output, peak live logical cells and native memory. Repeating a cursor or moving an effect requires additional laws. |
| Respond on time | [#1363](clock-change.md) transports lookahead k to ⌊k/2⌋ when both input and output sample ticks 0, 2, 4, … and the square commutes for all inputs. Odd ticks can hide a future read. Shift symmetry permits lookahead. In a different packet model, delaying startup preserves fairness but moves the first positive answer. Processing steps, event time and physical latency need separate comparisons. |
| Combine overlapping transactions | [#1364](transaction-witness.md) preserves a common order through a product and simulation. Two false read reports force opposite orders despite the same final store. Even an agreed order may violate an additional joint invariant. Validated atomic publication in finish order suffices for strictness. The durable protocol retains keys given the legal order and an empty initial history. Payload interpretation remains external. |
| One policy for every allowed schedule | [#1371](timed-schedules.md) checks every interpreter prefix against an independent table. Early execution can finish in three rounds with impossible reads. Ordered execution has both writes at four and the abort report at five. Idle ticks shift that bound. Require a nonempty offer list, reliable delivery, the specified atomic operations and no external interference. Availability remains a caller premise. |
| A specific command reply | [#1347](command-boundary.md) checks pure parsing, typed execution, status and rendering together. A swapped parser or stale renderer can leave the typed theorem intact. Keep selection identity separate from a lossy display. The 54 process observations test the installed path. Encoding, invocation, tools and OS remain trusted. |

## What changes for maintainers?

**Track consumers separately.** In [six installed releases](installed-pull.md)
(#1348) a newly absent name in an earlier provider leaves the answer alone
but changes what to watch on the next edit. Refresh dependencies even then.
A broken private proof need not disable the executable. Under fixed program
and provider bytes, changing the request from delivered values to an exact
checkpoint invalidates a compact representation. Adding the 91-instruction
cap then excludes the rich one. Record build inputs conservatively where
the narrower observation lacks an established reuse rule.

**Keep readable files and small discovery aids.** In [rotating maintenance](rotating-maintainers.md)
(#1345) eight fresh contexts completed two changes across two surfaces.
Three proof clients recovered the missing import. A local query found
two steps and missed the final argument. The old printer required a
projection. Fixed examples missed a handler swap. Retain independent
intent and general laws, measure repairs and context separately, and
avoid a frontend ranking from these small trials.

**Compare at the smallest useful boundary.** In [the finite transition](finite-surfaces.md)
(#1349), Agda and Lean independently check eight rows and trace laws.
A Lean client reuses the circuit proof. The identification of rows across
kernels is trusted. A finite graph forgets how implicits, recursion and
proofs were elaborated. Preserve each source's native arguments and proof
structure. This result does not settle an open Agda import.

## Continuing mathematical owners

The [preservation inventory](preservation-contract-inventory.md) and
[architecture assessment](preservation-architecture.md) remain the larger
map. The following boundaries distinguish completed examples from continuing
research. Issue numbers refer to the Conaled tracker.

* **Structures and logic.** [FirstOrder](../../FirstOrder.lean) exhibits
  the failure of a required exponential in its model. [Optional structure](../../Examples/OptionalTransport.lean)
  and [tensor laws](../../SquareKit/TensorLaws.lean) allow more selective
  assumptions. #235 and #290 own the wider transport architecture. #200
  and #36 retain dependent judgments, selected evidence and internal
  reasoning. In particular #1398 under #1409 asks for preservation of
  regular sheaf sequents along inverse image. A proof after transport
  would need a separate reflection argument to recover validity before
  transport. That task is open.
* **Computability.** [Selected observations](../../Examples/SelectedObservation.lean)
  and [separation](../../Applications/OracleComputation/Separation.lean)
  support the distinction between an available relative operation and an
  ordinary realizer. #522 and #523 extend relative computation. #771 and
  #772 own effective use of finite evidence.
* **Recursion and codata.** [Selected solutions](../../SquareKit/SelectedFixedPoint.lean),
  [guarded streams](../../Examples/GuardedStreamCompiler.lean) and
  [delivery](../../Applications/Progress/Streams.lean) require different
  hypotheses for least solutions, unique solutions and productive output.
  #109 and #763 own wider recursion and decomposition. #526 owns partial
  spine observations. #774 retains finite fusion.
* **Other guarantees.** [Arithmetic](../../Examples/ArithmeticPipeline.lean),
  [matrices](../../Examples/MatrixStack.lean) and [differentiation](../../Examples/JetScan.lean)
  provide other consumers. [Measured execution](../../Applications/Stack/MeasuredRealization.lean)
  and [finite delay](../../Applications/FRP/FiniteDelay.lean) have different
  resource hypotheses. #200 and #235 retain the comparisons with optimization,
  stability, probability mass, coherence and information loss. The bounded
  compiler studies supply no general adapter for them.
* **Implementations.** #27 and #196 own interaction and runtime contracts,
  #1413 covers selected executable observations, #754 protocol comparisons,
  and #225 and #581 durable realizations. #1012
  owns propagation through edits. #481 and #504 retain frontend work.
  #900 coordinates author-facing tests.

For the next investment, use one maintained program under #900. Let a new
library author change the representation while a caller changes the
observation. Ask the CLI for the first unsupported law, a still-runnable
ordinary path and the cost of rechecking only what survives. Compare with
a clean build. This would test the combination of separate installation,
discovery and explanation that the individual fixtures leave open.
