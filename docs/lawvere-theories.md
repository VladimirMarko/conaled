# Lawvere theories

[SquareKit/Lawvere.lean](../SquareKit/Lawvere.lean) supplies single-sorted,
finitary Lawvere theories and functorial models. A theory is an ordinary
Mathlib category with finite products and a distinguished object whose finite
powers exhaust the objects up to isomorphism. The empty power is included.
This permits nonskeletal presentations; it does not require that object
identity be natural-number equality.

A theory morphism preserves finite products and supplies an isomorphism on
the distinguished object. Identity and composition satisfy their laws.
`Model T C` consists of a functor into any category `C` with a
`PreservesFiniteProducts` proof; the target need not have every finite product,
only the products required by the interpretation. Model morphisms are natural
transformations. `Model.restrict` pulls models and their morphisms back along
a theory morphism. `Model.powerIsLimit` exposes the interpreted finite-power
universal property as a Mathlib `IsLimit` witness.

This uses the finite-power account of Lawvere theories and their models in
[Garner, *Lawvere theories, finitary monads and Cauchy-completion*, §§1 and 4](https://arxiv.org/html/1307.2963).
The implementation does not formalize that paper's finitary-monad equivalence.

## Constructing and interpreting a theory

[Operations.lean](../SquareKit/Lawvere/Operations.lean) constructs the category
from a clone: finite-arity operations, variables, substitution, and its three
laws. A morphism from context `m` to context `n` is an `n`-tuple of `m`-ary
operations. Composition substitutes the first tuple into the second.
The construction proves finite-product universal properties for arbitrary
finite families of contexts, including the empty family.

`Operations.Algebra` interprets operations on a carrier, preserving variables
and substitution. Its `model` derives the categorical interpretation and
finite-product preservation. `Operations.Map` gives the analogous construction
for theory morphisms from maps preserving variables and substitution.
These proofs are shared by the concrete instances.

[Presentations.lean](../SquareKit/Lawvere/Presentations.lean) uses the existing
`FinitaryTerm` syntax. A `Presentation` specifies symbols, their finite arities,
and unconditional equations in finite contexts. `Equal` closes those equations
under equivalence, operation congruence and simultaneous substitution.
Quotient terms supply `Presentation.operations`.

`Presentation.guarded` embeds this presentation into the existing
`GuardedTheory` interface with no predicates or rule premises. Its models
interpret quotient terms through `Presentation.algebra`; soundness is proved
for every derived equality. Conversely, assigning symbols to another clone's
operations and proving the equations supplies `Presentation.interpretation`,
then `Operations.Map.theoryHom`. This is not a completeness theorem for general
guarded derivations. Predicates and conditional rules remain in their native
interface.

## Existing mathematics

[Concrete.lean](../SquareKit/Lawvere/Concrete.lean) connects the existing uses:

- `unaryPresentation` admits existing unary presentations, including their
  union and tensor equation schemes. `unaryModel` recovers their existing
  models through guarded soundness and the shared quotient construction.
- `smoothOperations` uses the existing smooth functions and composition.
  `smoothAlgebra A` works for every existing `SmoothAlgebra.Structure A`.
  Smooth homomorphisms become natural transformations through `smoothHom`.
  The original finite-generator free-algebra equivalence remains available
  through its direct API.
- `DeMorgan.operations` uses the existing dimension expressions and equational
  congruence. `cubeHomEquiv` recovers the existing cube substitution hom sets;
  `cubeFunctor` proves preservation of identity and composition in that
  representation. `four` interprets the existing four-element separating
  model. `not_boolean` verifies that the shared theory still rejects the
  complement equation `i ∧ ¬i = 0`.

[Examples/Lawvere.lean](../Examples/Lawvere.lean) interprets a presentation with
a constant and an involution in smooth operations, restricts the real smooth
model along that theory morphism, and checks the resulting real operations.
It also checks composition order, the empty power, smooth freeness, cube
recovery and the De Morgan separation. Some arity and scalar annotations are
explicit where Lean's typeclass search does not unfold a composite model.
Ordinary smooth and cubical clients need no additional imports or parameters.

## Scope

[Issue #611](https://github.com/VladimirMarko/conaled/issues/611) delivered this
common API and its concrete adapters. The subsequent
[sums and tensors](research/lawvere-combinations.md) construct coproducts and
commuting tensors in `Operations`, recover the unary schemes, and state the
nonskeletal categorical comparison precisely. Equivalence with finitary monads,
enriched or countable theories, and completeness for guarded logic remain
separate mathematical developments.

## Evaluation and interchangeable representations

[Action.lean](../SquareKit/Lawvere/Action.lean) adds `Operations.Action O X`:
operations acting on an explicitly specified carrier `X`. Use it for scalar
evaluation, `Algebra` when packaging varying carriers, and `Model` for general
categorical semantics. `Action.algebra` and `Algebra.action` have exact record
round trips (`algebra_action`, `action_algebra`); neither drops laws or operations.
`Action.restrict_model` proves equality with categorical restriction, and
`restrict_id` / `restrict_comp` prove the restriction laws. These statements
include arity zero and independent operation and carrier universes. They do not
claim that every arbitrary-target model is an action on a type.

[The encoding clients](../Examples/LawvereEncoding.lean) check real negation,
a nullary zero, composed restriction, Boolean negation, and increment followed
by doubling at three. The real adapter states its carrier once:

```lean
abbrev smoothAction : Action smoothOperations ℝ := (smoothAlgebra ℝ).action
abbrev realAction : Action pointedInvolution.operations ℝ :=
  smoothAction.restrict interpretation
example : realAction.act negOp (fun _ => 3) = -3 := rfl
example : realAction.act zeroOp Fin.elim0 = 0 := rfl
```

On Lean 4.35.0, removing `(0 : Fin 1)` from the categorical negation client
fails to synthesize `OfNat (Fin (toSmooth.toFunctor.obj { size := 1 }).size) 0`.
The nullary client additionally needs `(0 : ℝ)` because the inferred carrier
is `(smoothAlgebra ℝ).Carrier`. Repeating restriction does not expose those
projections to instance search. These are elaboration failures; the annotated
expressions prove the intended equalities by `rfl`.

The investigation compared three interfaces:

| Interface | Caller obligations | Result |
| --- | --- | --- |
| Categorical map | Tuple of operations, output coordinate, explicit arity/scalar annotations | Existing clients pass; general target categories remain available. |
| Selective reducibility | Make `Map.toFunctor`, `Map.theoryHom`, and `smoothAlgebra` reducible | The unannotated real clients pass in a local experiment. Changing imported reducibility requires Lean's `allowUnsafeReducibility` override, so this was not adopted as a client convention. |
| Carrier-indexed action | Specify the carrier at the adapter boundary; supply an arity-indexed operation and its inputs | Scalar clients pass without output coordinates, local transparency options, or repeated numeral annotations. |

The action interface imports `Operations`, and existing direct smooth/cubical
clients are unchanged. Converting an opaque bundled algebra to an action
without giving the carrier type can still hide scalar instances; the typed
adapter above is deliberate. Raw quotient terms still need their presentation
and arity established, here by `negOp` and `zeroOp`. This is a bounded improvement,
not evidence that no better Lean encoding exists. A source-level reducibility
redesign remains possible if its benefits justify changing those abstraction
boundaries.

For the [language programme (#36)](https://github.com/VladimirMarko/conaled/issues/36),
these checked expressions provide an authoring test: interpret a constant and
an involution, compose restrictions, evaluate, and move between scalar and
categorical views without re-proving the algebra laws. The mathematical
requirement is coherent transport preserving projections and substitution,
including the empty context. Lean currently asks the author to expose carriers
and sometimes arities. A frontend could infer and insert those transports and
annotations; its goal should be the scalar expressions above with adapters
inferred from the interpretation, while retaining explicit categorical access.

## Recovering algebras and models

[Recovery.lean](../SquareKit/Lawvere/Recovery.lean) equips operation algebras with
homomorphisms preserving every operation, including constants. `Algebra.modelFunctor`
sends them to coordinatewise natural transformations. It is fully faithful:
naturality at projections forces a model transformation to act coordinatewise,
and naturality at operations proves that its generator component is an algebra
homomorphism.

`Recovery.coordinates M n` compares `M(n)` with `Fin n → M(1)` by an isomorphism
obtained from the preserved product universal property. This includes `n = 0`;
it requires no inhabitant of `M(1)`. `Recovery.algebra M` evaluates an operation
by assembling its inputs with the inverse comparison and applying `M`.
`Recovery.functor` also recovers homomorphisms. The natural comparisons
`Algebra.recoveryUnitIso` and `Recovery.counitIso` give
`Algebra.modelEquivalence : O.Algebra ≌ Model O.theory (Type w)`, with independent
operation and carrier universes. Mathlib's equivalence constructor supplies the
triangle identity without changing the forward or inverse functor.

This is an equivalence, not equality of representations. Recovering the tuple
model of an algebra `A` produces carrier `Fin 1 → A.Carrier`.
`Algebra.recoveryIso A` recovers the algebra up to isomorphism, while
`Algebra.recovered_act` exposes the scalar evaluation equation. Arbitrary models
may have finite powers that are not function types at all.

`Algebra.transport` moves operations along an equivalence of carriers;
`transportIso` proves it is an algebra isomorphism. Transport preserves identity
and composition (`transport_refl`, `transport_trans`). Thus a caller can keep a
convenient carrier representation without dropping operation laws.

[Skeleton.lean](../SquareKit/Lawvere/Skeleton.lean) handles every `Theory T`,
including nonskeletal theories. `T.operations` consists of maps from a chosen
finite power to `T.generator`; substitution uses product tupling.
`T.skeletonEquivalence` proves that the resulting context category is equivalent
to `T.Obj`. `T.generatorIso` compares the chosen one-fold power with the original
generator. No equality of these objects is assumed.

`Model.precomposeEquivalence` transports models along a category equivalence in
any target category. `T.algebraModelEquivalence` combines that transport with
operation-algebra recovery for type-valued models. Its inverse uses the chosen
one-fold power; `M.algebra` additionally transports the carrier along
`M.mapIso T.generatorIso` to give exactly `M(T.generator)`.
`M.algebraModelIso` proves that interpreting this algebra recovers the entire
model. Arbitrary-target models retain their categorical API; scalar algebra
recovery applies specifically to `Type w`.

[ConcreteRecovery.lean](../SquareKit/Lawvere/ConcreteRecovery.lean) upgrades the
De Morgan cube adapter to `cubeEquivalence`, including all substitution morphisms.
`smoothAlgebraHom_toNatTrans` identifies the shared interpretation of smooth
homomorphisms with the existing adapter under its original assumptions.

[Recovery examples](../Examples/LawvereRecovery.lean) check real and Boolean
operations, nullary constants, and smooth homomorphism recovery. A model wrapping
each whole context in `ULift` checks the increment/double calculation through
nonliteral powers. A theory with two distinct, isomorphic tagged copies of every
arity checks the nonskeletal construction. The De Morgan complement separation
remains unchanged. These tests distinguish the exact action/algebra round trips
from the algebra/model and theory/context equivalences.

## Subalgebras, congruences and quotients

[Subalgebras.lean](../SquareKit/Lawvere/Subalgebras.lean) gives `Action O X` a
`Subalgebra` type on the specified carrier `X`. It uses Mathlib's relation-free
first-order substructures, with a function symbol for each operation of `O`.
`ofClosed`, `act_mem` and `constant_mem` expose closure without requiring callers
to install first-order instances. The complete lattice has intersections as
meets and generated closure of unions as joins (`sSup_eq_closure`).
`closure_le` is the generation universal property. Homomorphism image and
preimage form a Galois connection, and each subalgebra has its subtype algebra
and inclusion.

[Congruences.lean](../SquareKit/Lawvere/Congruences.lean) defines a congruence as a
setoid compatible with every finite-arity operation. Its complete lattice is
ordered by relation inclusion. Meets are intersections; `sSup_eq_generated`
identifies joins with the least compatible equivalence relation containing the
union. `equivalenceSubalgebraOrderIso` also presents congruences as subalgebras of
`A × A` whose membership relation is an equivalence relation. No distributivity
assumption is imposed.

[Quotients.lean](../SquareKit/Lawvere/Quotients.lean) descends the operations using
Mathlib's finite-tuple quotient construction. `quotient_act_mk` states the
evaluation equation for every arity, including zero. `lift`, `mk_lift` and
`lift_unique` give the quotient universal property, and `kernel_mk` recovers the
original congruence. `quotientKernelRangeIso` identifies an arbitrary
homomorphism's kernel quotient with its image; `quotientKernelIso` specializes
this to a surjective homomorphism. Quotient order runs from finer to coarser:
`c ≤ d` exactly when the quotient map for `d` factors through that for `c`.
Surjective homomorphisms have equal kernels exactly when their targets are
isomorphic over the source.

There are two correspondence theorems for a congruence `c`:

- `subalgebraCorrespondence` sends a subalgebra of `A/c` to its preimage in `A`.
  Its codomain consists of **saturated subalgebras**: `c x y` and `x ∈ S` imply
  `y ∈ S`. Its inverse is quotient image.
- `congruenceCorrespondence` sends a congruence of `A/c` to its preimage relation.
  Its codomain is the interval `Set.Ici c` of congruences containing `c`.

Both are order isomorphisms. Saturated subalgebras have a complete lattice from
the saturation Galois insertion. Their meets are ambient intersections, but their
joins require saturation of the ambient generated join (`saturated_sSup_val`).

[Subobjects.lean](../SquareKit/Lawvere/Subobjects.lean) proves
`Subalgebra.subobjectOrderIso` for all categorical subobjects. The proof uses
`mono_iff_injective`, established by pullbacks without a restriction relating
the operation and carrier universes. A congruence's relation algebra is its
product subalgebra. Its projections form the kernel pair of the quotient map,
and the quotient is their pushout. Conversely, `InternalRelation.recoveryIso`
recovers any internal equivalence relation object, with both the isomorphism
and its inverse commuting with both projections. `InternalRelation.effective`
therefore supplies a Mathlib `EffectiveEquivalenceRelation` for the original
pair of maps.

[ModelLattices.lean](../SquareKit/Lawvere/ModelLattices.lean) carries these results
through `Model.originalRecovery`. For an arbitrary, possibly nonskeletal
`Theory T`, `M.Subalgebra` and `M.Congruence` use exactly
`M.toFunctor.obj T.generator`. The subobject classifier's membership equation
is the image of the original generator component; `kernel_rel` is equality of
that component's outputs. `quotientCarrier` compares the quotient model's
generator with the setoid quotient, and `quotientCarrier_mk` sends the model
quotient map to `Quotient.mk`. `quotient_evaluation` gives the corresponding
all-arity operation equation on the original generator. The module provides both
correspondences, kernel/image isomorphisms and arbitrary internal-relation recovery
at model level. These constructions allow empty carriers when the operations do,
and do not require literal function-type powers.

[GroupLattices.lean](../SquareKit/Lawvere/GroupLattices.lean) interprets the group
operations `FreeGroup (Fin n)` on a native group. Its order isomorphisms recover
subgroups and normal subgroups. The general saturated-subalgebra correspondence
becomes the subgroup correspondence above a normal subgroup; the general
congruence interval correspondence becomes the normal-subgroup correspondence.
The equations `subgroupCorrespondence_eq_native` and
`normalQuotientCorrespondence_coe` identify these maps with native quotient
preimage. [PresentedLattices.lean](../SquareKit/Lawvere/PresentedLattices.lean)
lets clients of a presented theory prove closure, compatibility or homomorphism
laws only for primitive symbols, reusing the existing term semantics.

[Lattice examples](../Examples/LawvereLattices.lean) use the public interfaces
under default transparency settings. They check a unary orbit closure,
generation beyond the union of two congruences, typed parity classes, native
group multiplication and constants, empty carriers in independent universes,
and transport of subsets, relations and quotient representatives. Wrapped
smooth powers and the nonskeletal tagged theory check the original-generator
equations. A wrapped relation object checks inverse recovery over both
projections. Rejection proofs rule out a subset missing an interpreted constant
and an equivalence relation that fails operation compatibility.
