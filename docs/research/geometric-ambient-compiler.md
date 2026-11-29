# Higher-order ambient compilation and geometric recovery

The bridge interprets the existing compiler's sum-free source fragment in
ordinary presheaves over selected polynomial affine spaces. Its arrows are all
scheme morphisms over the coefficient base between those spaces. A higher-order
program with representable endpoints decodes to a unique geometric morphism.
The function objects used during interpretation need no representability
witness.

[The checked client](../../Examples/GeometricAmbientCompiler.lean) passes a
captured function to a function-valued binder and applies that variable twice.
The exact existing `StaticFunction.Expr.mapPair.source` computes
`(x + x, x + x*x)`. `ambient_specification`, `geometric_recovery` and
`unique_geometric_recovery` connect this source to an independently written
polynomial pair and its actual scheme map. `all_stages` quantifies over every
selected stage and every over-base geometric point at that stage.

## Source requirements and the interface change

`Compiler.Target` supplies terminal, products, exponentials, coproducts and
distribution together. Its `Sound` interface compares the result with the
Set-valued `Val` and `eval`. This remains useful under its stated assumptions;
it does not turn exponential sections into arbitrary functions between section
sets. `FirstOrder.Target` needs only cartesian operations. The old additive
client and its no-exponential result retain their original contracts.

`STLCNaturality.Model` already permits arbitrary object interpretations and
proves preservation from local operation squares, but still requests all source
operations. Merely certifying that a term contains no sum constructors cannot
remove those fields. The new
[restricted fold](../../SquareKit/AmbientCompiler.lean) therefore traverses the
existing `CategoricalCompiler.Term` with an `Admitted` certificate. It admits
variables, unit, pairing, projections, lambda, application, let and primitives.
`Supported` recursively excludes sums from types, including open context and
primitive endpoint types. A certificate does not introduce a second term syntax.
Certificates for a fixed term are unique.

The selected model interprets only supported source types. Its operations are
indexed by those types; it does not require a closed structure on every object
of the ambient category. The `closed` constructor reuses `TerminalOps`,
`ProductOps` and `ClosedOps` when those global dictionaries are available.
`compile_restrict` agrees with the existing full interpretation, and
`compile_sound` recovers the old theorem on admitted terms under its unchanged
`Sound` assumptions.
`Compiler.lean` and its Std-only import boundary are unchanged.

This bounded change removes coproduct/distribution requirements from the
higher-order fragment. It does not infer a minimal operation set separately
for every term: the selected model supplies the supported arrow-type family,
and the constructed presheaf instance has full ordinary closure. First-order
clients continue to use their smaller interface. Dependent Pi is absent from
this source syntax, so neither dependent products nor exponentiable maps are
premises of this fold. A future dependent source must request its own
pullback/right-adjoint contract.

## Four interpretations and the design decision

| Route | Required data and preservation | Scope and cost |
| --- | --- | --- |
| Direct selected exponentials | Representing objects for the used `Hom(X × A, B)` families, evaluation/currying and parameter naturality; primitives as geometric arrows | Keeps geometric objects throughout when witnesses exist. #741 constructs the unit-domain case. It proves a selected ground-exponential obstruction over finite nontrivial rings. |
| Presheaf Yoneda | A category, primitive arrows, terminal/product comparisons and actual ambient exponentials; full faithfulness for endpoint decoding | Selected for this arithmetic consumer. No topology or descent premise is needed. Intermediate functions and open function parameters remain available. |
| Subcanonical sheaves | A site with subcanonicity or an exact full-faithfulness substitute; primitive arrows and the same constructor comparisons | Appropriate for local gluing and the separate #742 consumer. `SheafFunction`, `SheafCartesianClosed`, `SheafSliceFunction` and `SheafDependentProduct` already construct the relevant function and Pi operations. |
| Static specialization | Supplied first-order bodies in `StaticFunction.Expr`, capture-avoiding residualization and the existing first-order target assumptions | Retained as a complementary route. It removes the covered static higher-order forms without requiring closed geometry. It does not retain arbitrary runtime function inputs or function-valued outputs. |

Three independent design assessments examined foundations, implementation/use,
and alternatives before implementation. They supported the bounded presheaf
route and required corrections to the proposed source seam: a real restricted
fold, supported open types, categorical substitution, the literal `mapPair`
source and a separate unit-function output witness. Their initial reports and
the synthesis are preserved with the review evidence. This assessment selects
this bridge; it does not replace independent implementation acceptance review.

The arithmetic consumer supplies no need for higher identity or coherence, so
ordinary presheaves suffice. The selected affine family is not generally closed
under geometric principal opens or arbitrary geometric pullbacks. Its Yoneda
embedding makes no claim that testing arbitrary schemes only against these
objects is fully faithful. Enlarging the geometric category requires an explicit
size policy and, for restricted tests, an appropriate density theorem.

For sheaves, `SheafifiedYoneda.subcanonicalIso` explicitly assumes
`J.Subcanonical`. Sheafification alone gives the evaluation adjunction, not a
fully faithful geometric embedding. This is the distinction in
[Stacks, representable sheaves](https://stacks.math.columbia.edu/tag/00WO).
[Stacks, restriction of scalars](https://stacks.math.columbia.edu/tag/05Y8),
Proposition 97.11.5, supplies algebraic-space representability when the domain
map is finite locally free. That hypothesis does not hold for the affine-line
projection used by the captured ground function. The result supplies neither a
scheme CCC nor a selected polynomial-affine representative.

## Categorical correctness and universes

[Categorical environments](../../SquareKit/AmbientSubstitution.lean) prove
parameter naturality, renaming, substitution and beta application using the
existing category, terminal, product and closed laws. Open arrow-valued variables
are included in those induction domains. `interpret_compile` identifies the
environment interpretation with the restricted compiler. No desired source
correctness theorem is assumed as a model field.

[The static comparison](../../SquareKit/AmbientStaticFunction.lean) proves
`interpret_source_residual` for every existing `StaticFunction.Expr`, every
allowed open context and every categorical environment. Its `mapPair` case
uses the actual source lambda, arrow-valued bound variable, weakening and two
applications. It connects capture-avoiding substitution to categorical beta.
The old residual theorem still requires only `FirstOrder.Sound`;
`residual_direct` demonstrates those unchanged assumptions, without geometric
or closure premises.

[The presheaf construction](../../SquareKit/PresheafCompiler.lean) takes
`C : Type u`, `Category.{u} C`, and values in `Type u`. Its exponential is
Mathlib's `Functor.functorHom`, whose sections carry action on later stages and
naturality. The adapter uses the compiler's environment-first products and
proves beta/eta. Currying naturality is derived by `ClosedLaws.of_beta_eta`.
These ambient constructions are noncomputable. The raw categorical interfaces
support separate object and arrow universes;
this concrete presheaf specialization deliberately chooses matching universes.

[The geometric instance](../../Applications/AlgebraicGeometry/AmbientCompiler.lean)
uses `R : Type`, `CommRing R`. `Space R` is a small wrapper around first-order
types, and its homs are the existing `GeometricHom R a b`, all over-base scheme
maps between the selected affine spaces. Although `Scheme.{0}` has object
universe `Type 1`, these homs and selected objects are in `Type`. Thus the
presheaf closed instance applies without silently resizing the category of all
schemes.

`endpointIso` and `contextIso` compare the recursive interpretation with
representables. Polynomial primitives are conjugated by those comparisons.
`ambientMap_laws`, `firstOrder_preserves`, `compile_embed` and
`compiledSource_residual` connect the restricted source, the existing geometric
compiler and Yoneda. `sourceArrow_spec` then gives geometric recovery for the
whole static fragment. The example's independent coordinate calculation supplies
the final specification, rather than defining that specification by decoding.

## Recovery and its limits

For any ambient arrow between representables, `decode` evaluates at the identity
point. `decode_stage` proves that every other stage component is precomposition
with the decoded geometric arrow. `decode_unique` and `encode_reflects` give
uniqueness and reflection. `productIso`, `productIso_pair`, `encode_pair_iff`,
`encode_comp` and `encode_comp_iff` supply preservation and reflection for chosen
products and composition. The geometric product property comes from the actual
scheme pullback proved in #740, not a product of ordinary point sets.

The function-output case has a different obligation. `unitExponentialIso`
constructs `A ≅ A^1` in the ambient category and proves evaluation/currying
formulas. The source `functionSource` returns `lambda (_ : unit), x`;
`function_geometric_recovery` decodes it using that witness.
`unit_curry_comparison` connects the ambient curry to #741's `unitCurryEquiv`
for every polynomial body, explicitly swapping argument-first and
environment-first products.

There is no representability premise for the ground-function intermediate in
`program`. The retained `no_geometric_ground_exponential` theorem excludes
selected affine representatives over finite nontrivial rings. It does not
exclude representatives outside that selected category or assert an obstruction
over all coefficient rings. A missing representability witness elsewhere is
not a nonrepresentability proof.

## Positive and separating stage tests

`nonidentity_reindexing` composes the input with the geometric endomorphism
`X ↦ X+1` over the integers, proves the resulting polynomial pair and retains
`shift_not_identity`. `reindexing_square` proves the corresponding universal
square. `openApplication_at_stage` applies an arbitrary internal function
section, so the supported input need not arise from a static lambda literal.

`eraseVariables` sends a scalar polynomial section to its constant coefficient,
viewed as a constant polynomial. For the identity scalar section and translation
`X ↦ X+1`, erasure after restriction produces one while restriction after erasure
produces zero. `eraseVariables_not_natural` proves failure of that square;
`eraseVariables_not_ambient` excludes an ambient natural transformation with
those section functions. This is a concrete rejection, not a premise asserting
that naturality fails.

Sums are audited separately. The chosen affine category has no supplied geometric
coproduct constructor. A pointwise presheaf sum chooses one tag for the whole
test object. `mixed_tags_not_pointwise_sum` checks the finite-set counterexample:
a map from a two-point test object can use different summands at its two points,
and is not in the pointwise sum of the two hom sets. In schemes, the analogous
example uses a disconnected test `S ⨿ S` over a nonempty base. The finite-set
separator is checked; this scheme formulation is the explanatory analogue.
Subcanonicity alone is not claimed to preserve coproducts. The source bridge
excludes sums, so it does not need fabricated sum operations.

## Reuse and author work

A direct caller still supplies first-order syntax and a coordinate specification.
A static caller supplies first-order bodies and arguments and can use the
original residual compiler. The ambient builder additionally supplies the
category, actual closure and primitive comparisons. Those proofs are shared:
new callers of `sourceArrow` do not reprove substitution, products, Yoneda
recovery or the source/residual theorem. They still write typed source terms and
an independent specification. Arbitrary higher-order clients use `Admitted`
certificates and must supply endpoint witnesses when their result type is not
already covered. The unit-function example makes that extra obligation visible.

This comparison accounts for builder setup, shared proofs and repeated caller
bookkeeping. It is not a measured author-productivity ranking. Both the direct
and residual presentations remain available under their original assumptions.
