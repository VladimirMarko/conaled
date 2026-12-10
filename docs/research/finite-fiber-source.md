# Finite-fiber source witnesses

[#828](https://github.com/VladimirMarko/conaled/issues/828) integrates a derived
step of [#746](https://github.com/VladimirMarko/conaled/issues/746). For an
arbitrary parameter context, family `A`, indexed natural bound `n`, open map
`e : A → Fin n`, and index `i`, uniform open injectivity of `e` gives a chosen
source term of the exact type
`Π z : F, Π w : F, Id F z w`, where `F = Σ y : A, Id (Fin n) (e y) i`.
The proof then recognizes `F` as a proposition and derives permitted recovery
from its truncation. It does not decide membership or supply a fiber inhabitant
without a truncation input.

## Source construction

| Module | Interface and contribution |
| --- | --- |
| [Sigma.Pairwise](../../SquareKit/Internal/DependentJudgments/Sigma/Pairwise.lean) | Typed `pairwiseMapDerivation`, coordinate equations and `pairwiseBodySub`. Existing `Tm.pairwiseApply` uses the same proof. These are derived comprehension laws, with no new primitive or caller-supplied law fields. |
| [Sigma.InjectiveFiber](../../SquareKit/Internal/DependentJudgments/Sigma/InjectiveFiber.lean) | `injectivityContext` and `injectivityBody` state uniform open injectivity. `injectivityApplyTerm` specializes it at arbitrary substituted elements. `fiberPathUnder` combines their image paths, invokes injectivity and uses the existing dependent Sigma pair-path proof. The generic result has an arbitrary codomain and explicit second-coordinate proposition/reindexing obligations. |
| [Finite.FiberAuthoring](../../SquareKit/Internal/DependentJudgments/Finite/FiberAuthoring.lean) | Typed finite authoring operations hide signature transport and schema instantiation. Existing finite identity propositionhood and stable substitution discharge the generic obligations. Transport templates and normalization lemmas remain private. |
| [Finite.Fibers](../../SquareKit/Internal/DependentJudgments/Finite/Fibers.lean) | `finiteFiberIsProp` returns the chosen expression with its exact two-Pi typing derivation. `finiteFiberProposition` recognizes it; `finiteFiberRecovery` derives the existing truncation-eliminator term. Ambient source assumptions and expressions remain arbitrary. |

The proof does not use enumeration or decide predicate membership. Finiteness
supplies propositionhood of the relevant identity types. The general Sigma
argument remains available independently of the finite specialization.

## Actual interpretation and controls

[SheafFiniteFiber](../../Examples/SheafFiniteFiber.lean) applies `Derivation.sound`
to these certificates in the existing smooth finite stable model.
`fiber_eval` identifies the source fiber with the actual Sigma/identity family;
`proposition_type_eval` identifies its exact dependent-function proposition type.
`interpretedWitness_eval` and `interpretedRecovery_eval` pin the extracted terms
to evaluation of the chosen source expressions.

`recoveryMap` is the actual map from the truncation display to the fiber display.
`recovery_projection` proves that it lies over the original parameter.
`recoveryMap_eq` compares it with the existing semantic truncation eliminator,
and `recovery_beta` proves its composite with introduction is the identity.
The comparison uses propositionhood obtained through the source witness.

`injectivitySection` constructs the required open section from injectivity in
every local fiber, rather than assuming the final proposition judgment.
`subfamilyWitness` and `subfamilyRecovery` apply this construction to arbitrary
closed subobjects of the indexed finite family. `membership` identifies fiber
inhabitation with the original predicate, with no decidability assumption.
`singletonWitness` and `singleton_membership` retain an arbitrary proposition
on the parameter sheaf. `emptyWitness` and `empty_fiber` check closed bottom:
its fiber is inhabited precisely at empty-covered stages. The control retains an ambient
index while making the subobject empty.
`witness_under_substitution` reapplies the source construction after an arbitrary
parameter map, with no injectivity requirement on that map.

The source grammar uses `Type`-valued variables and the existing admitted
signatures. The concrete smooth sheaf model has `Type 0` sections and explicit
`ULift` values in its structural interpretation. No universe resizing or new
semantic capability is introduced. Extracting a term from its sound evaluation
uses classical choice in external Lean; its evaluation equation fixes that term.
This is not a constructive Agda adapter or a new source choice rule.

## Remaining parent obligations

Uniform open injectivity is not yet compared with the original Cubical
embedding presentation. Reapplying the theorem after substitution is not an
equality of the whole chosen source witness before and after substitution.
Those comparisons, span normalization and inverse maps, internal enumerable
witnesses, and the original ProperlyFinite consequence remain #746.
[#806](https://github.com/VladimirMarko/conaled/issues/806) and
[#807](https://github.com/VladimirMarko/conaled/issues/807) retain the full request
and integrated acceptance obligations.

The integration starts from `1737c901cd343873bd6ea9bb2a8ca63aae6543a5`, after
#817 and #818. The original request pin is
`f2ff5bece27786523d97863f225f0100f594c804`. The bounded interface decision followed
three independent design assessments; their reports distinguish inspected
source from checked implementation. Exact candidate validation and both review
outcomes are recorded in #828's delivery receipt when published.
