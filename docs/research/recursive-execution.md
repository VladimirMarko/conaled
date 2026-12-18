# When does a compiled recursive call return?

For [#109](https://github.com/VladimirMarko/conaled/issues/109), the test is
whether a particular answer belongs to the selected meaning exactly when
generated code can deliver it. The answer includes whatever the result type
retains. In the countdown it contains the entire trace. In search it can
also be evidence that the input ended without a match.

## Choosing a solution (#1456)

| Body and admission | What selects the answer | What carries to execution | Author supplies |
|---|---|---|---|
| [Finite fold](recursive-compilation.md) over a list | Structural equations | Compiled scalar steps and postprocessing, fusion on reachable states | Algebra and reachable invariant |
| [Ranked iteration](../../SquareKit/Iteration.lean) with a decreasing natural measure | First successful guard | Finite runs transport through [related states](../../Applications/Resources/MeasuredLoop.lean) | Rank for total execution, guard and step agreement |
| [Guarded feedback](modular-guarded-streams.md) with a seed | Unique solution by finite dependence | [Clock execution](../../Examples/CodataComparison.lean) agrees at every tick | Guard or delayed state and progress conditions |
| [Continuous endomap](../../SquareKit/SelectedFixedPoint.lean) on a pointed ω-CPO | Least solution by approximation from bottom | Strict continuous intertwining preserves the chain. Below we realize a discrete fragment. | Order, continuity and a suitable representation map |
| [Admissible feedback](selected-admissible-feedback.md) | A supplied witness selects a state and output | Product and reindexing preserve choices. A witness alone gives no algorithm for finding it. | Selection and congruence for the observations |
| [Indexed partial computation](context-dependent-partial-computation.md) | Least solution in dependent families | Reindexing and observation. Below we implement the countdown. | Indices, certificate and computational content |

The same equation can admit many solutions. In the [swap example](simultaneous.md)
equal components solve the equation even when the least pair is bottom.
The [feedback counterexample](../../Examples/SelectedFeedback.lean) makes
the choice observable. A recursive binder must specify how selection works.

[RecursionLaws](../../SquareKit/RecursionLaws.lean) extends the continuous
inner solution of [#763](../../SquareKit/Simultaneous.lean). Substituting
a continuous parameter map commutes with solving each section. The parameter
space itself need not have bottom. Sliding says f(μ(g ∘ f)) = μ(f ∘ g).
Each solution maps to a fixed point on the other side, so minimality gives
both inequalities. This works even when f creates information from bottom.
For instance, [fill](../../SquareKit/PartialLoop.lean) already knows the
returns in a decision table with every recursive entry unknown.
Sliding it past dispatch proves the staged adequacy theorem. Using strict
transport here would lose that instance.

Double dagger equates solving y = F(x,y) then x = y(x) with solving
x = F(x,x). A diagonal solution bounds the inner solution at that parameter.
Conversely the nested answer solves the diagonal equation. In
`partitioned`, a classifier directs calls to one of two tables.
`first_partition` recovers exactly the original search observations.
For two different bodies use the [simultaneous decomposition](simultaneous.md).

The [earlier comparison](recursion-and-reactive-priorities.md) distinguishes
guarded trace laws from a raw feedback operation. In particular the pinned
[Felix function instance](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/Instances/Function/Raw.agda#L33-L37)
takes a witness for every input and projects its chosen output. The ordered
construction instead derives the selection from bottom and continuity.

These are specific least-solution identities. A categorical Conway interface
would still need the laws stated uniformly for arrows with shared external
parameters, including parameterized composition with product rearrangements.
A trace construction would need a defined feedback operation and coherence
including vanishing, superposing and yanking. A guarded interpretation also
has to preserve admissibility and account for delay. We make no transfer of
these laws to arbitrary witnesses or to all targets.

## Compiling a single tail call (#1457)

[PartialLoop](../../SquareKit/PartialLoop.lean) admits a finite typed tree
of tests with different input types in the two branches. A leaf returns a
value or jumps with new registers. The compiler traverses this syntax once
to build function code with return and loop continuations. Its local law
holds for arbitrary continuations. The caller supplies executable classifiers
and register operations. A primitive may hide considerable work. There is
no extraction of primitives from arbitrary Lean equations or machine-code
generation here.

For input s and budget n the square is

~~~text
s ───────── n iterations of the semantic operator from bottom ──► Part A
│                                                                  ▲
│ inject as pending                                                │ observe
▼                                                                  │
A ⊕ S ─────────── n ticks of generated code ──────────────────► A ⊕ S
~~~

One tick is one complete body, with a delivered result absorbing further
ticks. A return denotes a singleton partial value. A jump consults the
previous approximation at the new registers. Induction gives `finite`.
Membership in the supremum of a chain of partial values has a finite
witness. Hence `adequate` gives both directions for the exact same answer.
This step uses discrete results. An infinite stream need not appear at
any finite stage. The semantic supremum is never evaluated by the target.

`cuts` proves equality before observing, retaining the registers for every
list of budgets, including zero cuts. In contrast, [bounded search](../../Applications/Progress/Evaluation.lean)
reports the exact successful step count and forgets suspended registers.
With a rank, [runUntil](../../SquareKit/Iteration.lean) can deliver without
a supplied budget. The checked `ranked` comparison derives eventual delivery
of that very result using `until_mem` and the first-hit relation. Here compiler traversal and bounded execution terminate
even when the source has no result.

In the [indexed countdown](../../Examples/CompiledCountdown.lean) each
continuation saves a counter in reverse order. The final return adds zero
and reverses. From 2 at size 4, two ticks leave (0,[1,2]). Three deliver
4 in Fin 5 with [2,1,0]. Disabled registers stay unchanged for every budget.
`bounded_delivery` identifies all target outputs with the encoded dependent
approximants and `delivery` does so for the selected solution. Encoding
retains both data fields and omits proofs. This implementation replaces
the non-tail trace construction with an accumulator. Its linear reversal
is charged as part of a single return tick.

## Searching codata (#1458)

[ProducerSearch](../../Examples/ProducerSearch.lean) reads the independent
[sequence semantics](../../Applications/Progress/Sequence.lean). On a
partial spine, bottom gives no decision, nil witnesses exhaustion and a
cons tests its head before consulting the tail. A decision survives every
extension. Thus existence of a deciding spine in the ideal characterizes
the least answer. `ordered` proves the sharper equality at each pull budget.

~~~text
source cursor ───── search for the sum of budgets ────► answer or residual
      │ encode                                                  │ id ⊕ encode
      ▼                                                         ▼
target control ─── resume search at each cut ────────► answer or control
~~~

`sessions` uses a step simulation preserving silent work, values and end.
`rows_search` applies it to the generated [nested rows](nested-producers.md).
Fusion preserving only the ideal preserves the eventual result. Inserting
a silent step before an immediate hit already changes a one-tick decision.
An endless stream of misses and perpetual silence have different histories
but neither yields a result. A finite list of misses can instead return
a witnessed end. The [bounded scan](retained-first-hit.md) has an input
limit. Productivity alone supplies no bound on the first match.

## Language decision

Keep the three ordered laws and the partial loop as library constructions.
The [codata comparison](codata-generality.md) compiled only the size in its
least example. We now compile a decision tree for the worker as well.
The author still chooses registers, writes total branch operations and proves
their connection to the intended meaning. Preserve that boundary for the
branching, simultaneous and repair experiments under #109. Use #1462 to
test independent author effort before committing to syntax. #235 owns wider
transport, #289 dependent models and #36 internal language integration.
