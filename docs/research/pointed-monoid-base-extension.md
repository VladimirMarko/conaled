# Pointed-monoid base extension

[The implementation](../../Applications/Geometry/PointedMonoidAlgebra.lean)
constructs the left adjoint from commutative monoids with absorbing zero to
commutative unital rings. [The clients](../../Examples/PointedMonoidAlgebra.lean)
exercise its universal property, two successive induced maps, and its zero
conventions. This implements [#735](https://github.com/VladimirMarko/conaled/issues/735)
under the conventions in the [framework comparison](f1-framework-comparison.md).

## Construction and public interface

`PointedMonoidAlgebra.PointedCommMonCat.{u}` bundles a type in `Type u` with
`CommMonoidWithZero`. Morphisms are Mathlib's `MonoidWithZeroHom`; identities
and composition use its existing operations. The category imposes no
`Nontrivial` assumption. `CommRingCat.{u}` likewise includes the zero ring.

For a pointed monoid `M`, `Extension M` is the ideal quotient
`MonoidAlgebra ℤ M ⧸ Ideal.span {MonoidAlgebra.single 0 1}`. The ideal kills the
basis vector at monoid zero. `unit M : M →*₀ Extension M` sends each element
to its basis class. The multiplication of basis classes is the original
monoid multiplication.

`lift f` extends any `f : M →*₀ R` to a unital ring homomorphism. It is built
from Mathlib's monoid-algebra lift and ideal-quotient lift: the generating
relation vanishes because `f 0 = 0`. `lift_unit` computes the extension on
basis classes. `hom_ext` makes equality of ring maps a pointwise obligation
on the original monoid. These establish the equivalence

```lean
homEquiv : (Extension M →+* R) ≃ (M →*₀ R)
```

The direct interface permits different source and target universes.
`extensionFunctor`, `forgetToPointed` and `adjunction` package it as an actual
Mathlib adjunction within each universe. `lift_comp` and `comp_lift` prove
naturality in both arguments. `map_id` and `map_comp` prove functoriality of
induced ring maps. `counit`, `left_triangle` and `right_triangle` give the
unbundled evaluation and triangle identities; `adjunction_left_triangle` and
`adjunction_right_triangle` expose the bundled identities as well.

The extension freely adds finite integer linear combinations, addition,
additive inverses and distributivity, subject to the given multiplication,
one and absorbing zero. The forgetful functor retains the entire underlying
set, multiplication, zero and one, but discards the chosen addition and
additive inverse operations. The adjunction does not assert that its counit
is an isomorphism for every ring, or that an arbitrary monoid can recover
ring addition.

## Recoveries and generators

`withZeroEquiv A` proves
`Extension (WithZero A) ≃+* MonoidAlgebra ℤ A` for every commutative monoid
`A`. Its generator formula sends the class of an ordinary element `a` to
`MonoidAlgebra.of ℤ A a`. `withZeroEquiv_natural` proves compatibility with
every monoid map, using Mathlib's induced monoid-algebra ring map.

| Pointed source | Ring comparison | Universal property and generator compatibility |
|---|---|---|
| `Initial.{u} = WithZero PUnit.{u+1}` | `initialEquiv : Extension Initial ≃+* ℤ` | `initialIsInitial` and `initialMap_unique` establish initiality; `initial_lift_comparison` identifies its extension maps with integer casting. |
| `Free = WithZero (Multiplicative ℕ)` | `polynomialEquiv : Extension Free ≃+* Polynomial ℤ` | `freeHomEquiv` classifies pointed maps by one arbitrary element. `polynomialEquiv_generator` sends the generator to `X`; `polynomial_eval_comparison` identifies the induced ring maps with ordinary polynomial evaluation. |
| `Laurent = WithZero (Multiplicative ℤ)` | `laurentEquiv : Extension Laurent ≃+* LaurentPolynomial ℤ` | `laurentHomEquiv` classifies pointed maps by one unit. `laurentEquiv_generator` sends the generator to `T 1`; `laurent_eval_comparison` identifies the induced ring maps with Laurent evaluation at that unit. |

`freeRingHomEquiv` and `laurentRingHomEquiv` compose the pointed universal
properties with the general extension equivalence. They classify maps from
the extensions by an element or a unit, respectively. Their injectivity gives
`free_hom_ext` and `laurent_hom_ext`. The polynomial and Laurent models use
small source types, while their universal properties allow targets in every
universe. The category and its initial object are universe-polymorphic.

## Zero conventions and checked clients

`uncontracted_zero_ne_zero` proves that the zero-indexed basis vector in the
ordinary integral monoid algebra is nonzero. Consequently, using that algebra
without the quotient would violate the intended pointed universal property.
The quotient unit preserves zero by construction.

For every subsingleton pointed monoid, `extensionSubsingleton` proves its
extension is a zero ring: the unit identifies zero and one. `trivialEquiv`
provides an explicit ring isomorphism from the extension of `PUnit` to `PUnit`.
The example `zero_ring_client` also constructs a ring map into the zero ring
for every pointed source. None of these claims relies on a nontriviality
hypothesis.

The examples evaluate the free generator at two through `lift`, prove
uniqueness for an independently supplied pointed map, and compose the maps
sending the generator to its square and cube. They prove equality of the
complete composite ring maps, identify the resulting generator image with
its sixth power, evaluate it to 64, and transport it to `X ^ 6` through the
polynomial comparison. A Laurent client evaluates the invertible generator
at minus one.

## Statement review and boundaries

The construction derives the hom equivalence from the ideal quotient; it does
not take that equivalence as an assumption. The naturality equations cover
all maps, and the triangle equations have the correct source and target
objects. The generator comparisons connect the recovered rings to the same
universal maps used by callers. The initial object, nontrivial integer target,
and trivial pointed source check distinct nullary and zero conventions.

Focused Lean builds check the core and retained examples. The candidate's
integrated build, exhaustive proof audit, and independent Standards/Spec
review are recorded in its acceptance evidence. The headline declarations'
axiom inspection uses only `propext`, `Classical.choice` and `Quot.sound`.
These checks establish the formal statements, not a geometry comparison.
No spectrum, band, blueprint, or choice between geometric frameworks is part
of this interface.
