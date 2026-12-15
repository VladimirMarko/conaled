# A project that another author can use

[Run the checked projects](entries.md) for the scoped and sensor examples.
[Draw once](draw.md) and inspect the proof for a new binding operation.

**Build a runnable project interface now. Let libraries define what
counts as an interpretation and what survives translation.** Two
authors should be able to name projects and import each other's work
without patching a global registry or editing generated code. A third
should be able to select an open program, give it fresh inputs and
inspect the proof that links it to its specification.

## Why change the boundary?

The [scoped trial](../scopes.md) already lets an author define a
language, a direct interpretation, a symbolic interpretation and a
relation between them. An independent change ran the body again on
its first result. The existing induction still worked because a
child proof covers every related assignment. This generality came
from the mathematical library.

Installation takes more work. The [producer](../../../../scripts/forms.py)
chooses the library and the namespace for a whole file. The
[runner](../../../../experiments/expressions/scope/Run.lean) selects
a particular program and knows how to print its stack instructions.
The [reader](../../../../experiments/expressions/family/ReadPlan.lean)
separates general agreement from a specific choice. Changing the
domain can require a new runner, a new selector and new exports.
In the [held-out trial](../held-out.md), even the compiler comparison
was supplied later by the coordinator. It would be premature to
promise an independent author that the current composition of these
tools suffices.

## Where composition belongs

Consider detailed readings 0, 1, 2, 3. Two maps compress the readings.

| Reading | Grade | Alarm |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 0 | 0 |
| 2 | 1 | 0 |
| 3 | 2 | 1 |

The language has variables, a unary change and an inspection binding
one variable. Inspection at the detailed setting applies its body to
both 0 and 1. If the results have the same grade, return the first.
Otherwise return 3. At the other settings just run the body at 0.

Start with identity change. A body that respects the grade map must
give the two variants equal grades. Inspection therefore preserves
grades. The next step preserves alarms because both inspections sample
zero and grade zero has alarm zero. Each step satisfies
[`Compatible`](../../../../Examples/ScopeLibrary.lean). Applying
`transfer` twice gives the result for every open program. Each
intermediate variable assignment comes from mapping the original
assignment to its grades.

Now ask for that same local premise directly between readings and
alarms. Consider a body which changes reading 1 to 2 and leaves the
rest alone. It preserves every alarm with identity as its alarm
counterpart. Yet inspection sees different grades, returns 3 and
raises an alarm. Inspecting identity at the alarm setting returns
zero. No middle body could map grade zero to both zero and one.
Both maps are surjective. The missing middle function explains why
the local premise fails even though all original programs agree.

Which bodies can an author actually supply? With identity change,
`zero_or_var` proves that each detailed term returns zero or one
of its variables. The choice is uniform in the assignment. Fix the
outer environment and vary the bound variable. The resulting function
is identity or constant. Conversely the author can supply identity
with the bound variable and any constant with one free input set to
the required value (`body_iff`). The offending function changes
1 to 2 but fixes 0 and 3, so neither form can express it.

[The Lean example](../../../../Examples/VariantCheck.lean) also
settles what happens when unary change becomes programmable.
By `agrees_iff`, every open program respects the alarm map exactly
when two tests pass. First, applying the detailed change u and then
reporting must give the same alarm as reporting and then applying
the alarm change v. One use of change on a free variable tests this
for every reading. Second, u must send 0 and 1 to readings with
equal grades. Given the first test, `criterion` explains the second.

* For sufficiency, choose one reading per grade and apply u to it.
  The grade of the result is well defined since only the first grade
  has two representatives. This supplies the missing middle action.
* For necessity, inspect the change applied to the bound variable.
  If grades differ but alarms agree, neither output can raise an
  alarm. Only one grade does that. Detailed inspection nevertheless
  raises the alarm and the coarse inspection does not.

Swapping 0 and 1 preserves agreement on every open program.
Changing 1 to 2 breaks program agreement under inspection even
though the change alone preserves the alarm. For both choices,
indeed for **any** unary changes, the stronger local inspection
condition on unrestricted child functions fails (`failure`).
This counterexample for two surjections leaves intact
[composition for equivalences](../../../../SquareKit/Internal/Cubical/NativePreservationComposition.lean)
and its stronger hypotheses.

## What to build and how to decide

The [brief](brief.md) and three assessments concern the
[forty-sixth checkpoint](../tariff/README.md). They used static
inspection and predated the checked variant result. They agree on
the next deliverable but suggest different ways to test it.

1. Follow the [contract assessment](contract.md) by letting authors
   compose program theorems directly. An optional library can derive
   these from stronger local obligations. Use the variant language to
   test both options. A model record requiring local composition by
   default would miss this example.
2. Start [the project interface](https://github.com/VladimirMarko/conaled/issues/1107)
   with explicit imports, ordinary declarations and typed entry points.
   Run the same program with no inspector or optimizer. Separately
   check the selected name and evidence, including an equal-valued
   redirect. Record how Lean supplies universes, conversion, induction
   and proof checking. An admitted declaration still leaves questions
   about the selected runtime implementation.
3. Use the [author assessment](author.md) to set up
   [a tape trial](https://github.com/VladimirMarko/conaled/issues/1108).
   It distinguishes sharing from consumption in an ordinary compiled
   program. Freeze the toolchain before the new operation is chosen.
   Require both authors to run, check and extend the language with
   the same assistance. Record every host adapter. If only the direct
   Lean project succeeds, ship that route while isolating the failed
   author step.
4. Keep the [alternative assessment](alternatives.md) as a separate
   [streaming trial](https://github.com/VladimirMarko/conaled/issues/1109).
   A language presented by observations and transitions tests whether
   a common project interface silently requires a particular syntax
   tree or a fixed carrier for every successor. Equal acceptance
   can hide a different parse. Require a selected witness.

Use the tape trial first. It adds a new observable to working compiler
machinery. The parser trial changes both the presentation and the
observation. A failure there alone would leave the cause ambiguous.
If both need recurring theory-specific host changes, revisit the import
and evidence interface before standardizing either mathematical route.
