# Composing interpretations as an author

**Build one reusable comparison first. Test two ways to give it to
authors.** Keep a shared component and two uses visible in the same
experiment. The next decision concerns what a file author can express.
It does not require a new primitive for models, a graph of declarations
in the core or a commitment to one language.

The [brief](next-trial/brief.md) and all three independent assessments
use [779a4a10](https://github.com/VladimirMarko/conaled/tree/779a4a10864c66040336371f5fdce1914346f494).
These are paper exercises and inspections of existing work. None of the
proposed author trials or new theorems is a result of this assessment.

## What to compare

The [author assessment](next-trial/author.md) found a useful control.
Take the [spin maps](../../../experiments/interpretations/spin.maps)
and [proofs](../../../experiments/interpretations/spin.proofs).
The prior [proof trial](proof-scripts.md) changes one of 46 map rows
and one of 60 proof rows to run the second route. A substitution script
can already make the edit. A dedicated language must earn its keep by
making it easier to check what the two results have in common.

In the `test` model, `flip` sends 1 to 2 and `fixed` sends 1 to 1.
Both fix zero. Both act as identity in `simple`. An author could verify
a law on both routes or run both at zero and still miss a difference
on `move`. Changing the proof of the common suffix from `flipped` to
`alternate` can change the leaves used on one route without changing
any output. Ask for both kinds of evidence.

The [contract assessment](next-trial/contract.md) suggests a stronger
observation. [Interpretation](../../../SquareKit/FirstOrderInterpretation.lean)
already translates syntax, composes maps and pulls target meanings
back to source operations. [Relational comparison](../../../SquareKit/FirstOrderComparison.lean)
then works on a common source. For the
[turn tables](../../../experiments/interpretations/turn.maps), compare
the image `zero` with `shift(diff(zero,zero))`. The latter gives 2 in
`basic` and 0 in `changed`. Parity hides the first difference. A
universal comparison also needs to check the nonconstant symbols and
**all related arguments**, including unequal ones. Report when no
input pair is covered. Agreement on runs in an empty relation can be
vacuous, even if the source has a constant.

The two views agree that a name should identify a particular
declaration. A model [table](../../../Examples/FiniteTheory.lean)
is indexed by carrier size, and missing cells default to zero. The
existing [reader](../../../Examples/InterpretationFile.lean) checks
against the target vocabulary. A new lookup by name and size could
silently bypass that check. Retain the vocabulary with the model and
check the selected laws separately. Record the endpoints, source
text, selected declarations, observation and claim in each replay.

## What the finite trial could miss

The [alternative assessment](next-trial/alternative.md) asks for a
language in which authors **define** a comparison. A finite reader
could keep accumulating commands for every new question. Instead try
named definitions with typed parameters and application, plus ordinary
pairing and projection as needed. Put operations and proofs in an
inspectable library. Count every facility still supplied by Lean,
especially binding, elaboration, equality and proof checking.

There is a concrete test outside finite tables. In the
[interval implementation](../../../Applications/Intervals/Arithmetic.lean),
the terms for `x + -x` and zero can both enclose the same rational
answer. On the unit box the expected boxes are [-2,2] and [0,0].
Returning zero can preserve enclosure while changing the exact box.
Two applications of `compile_contains` and a pointwise equality
should be enough to connect them. Require the author to assemble this
argument in the trial language. Importing an already assembled proof
would hide the very work at issue.

## Order of work

1. [#956](https://github.com/VladimirMarko/conaled/issues/956) compares
   pulled operations and compiled runs. Establish the precise converse
   and counterexamples in the library. A single satisfying model does
   not give a proof translation.
   [Lifting and recovery](../../../SquareKit/FirstOrderEquations.lean)
   concern derivations of each declared image. Keep them separate from
   a chosen interpretation satisfying the images.
2. [#957](https://github.com/VladimirMarko/conaled/issues/957) tests
   the shared suffix and the changed proof. Start with assembly of
   named fragments into existing jobs. Require a checked connection
   to the fragments on both routes. Compare the best small alternative
   on a fresh edit. If only varying model sizes helps, decouple model
   lookup. That result alone would say little about paths.
3. [#958](https://github.com/VladimirMarko/conaled/issues/958) tests
   ordinary expressions over a small explicit library. Give it the
   same finite task and the interval problem. Charge new host code,
   opaque imports and inference separately from author text and
   checking time. Preserve direct Lean and the specialized reader as
   controls. Require a change unseen by the interface designers.

The narrower reader could give clearer failures and less author work.
The expression route could support new observations without another
command. Neither advantage is measured here. Prefer retaining both
experiments over deciding by the number of existing finite examples.
Leave general path syntax and any core extension open until the costs,
failure cases and independent author evidence distinguish the options.
