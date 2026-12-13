# Scalar extension of a pullback of algebras

[The comparison](../../SquareKit/TensorPullback.lean) and
[worked cases](../../Examples/TensorPullback.lean) address
[#895](https://github.com/VladimirMarko/conaled/issues/895).
They use ordinary Lean types and Mathlib.

## Which map is invertible?

Take R-algebra maps u from D to A, v from D to B, f from A to C and
g from B to C, with fu = gv. The input says that sending d to (u d, v d)
is bijective onto the subalgebra of pairs with f a = g b. Let S be a
commutative R-algebra. Extend every vertex W to S ⊗[R] W and every
leg w to id ⊗ w, written w′. Prove bijectivity of the actual map

```text
S ⊗[R] D → {(x,y) ∈ (S ⊗[R] A) × (S ⊗[R] B) | f′ x = g′ y}
z ↦ (u′ z, v′ z).
```

Mathlib's `Algebra.TensorProduct.map` gives the legs and their laws.
`comparison` pairs the legs and restricts to `AlgHom.pullback` both
before and after scalar extension. Consequently `tensorComparison` is
already an S-algebra map. It takes s ⊗ 1 to (s ⊗ 1, s ⊗ 1), the
parameter map of the target. `equiv` uses `AlgEquiv.ofBijective` to
recover the inverse with its laws. `equiv_apply` preserves the forward
map definitionally and `inverse_parameter` recovers s ⊗ 1. Neither
proof of bijectivity assumes any preservation after extension.

## Two proofs of the same claim

- **Basis.** R and S can be commutative semirings. D, A, B and C can
  be semirings with central R-action. Supply a basis of S over R.
  `TensorProduct.equivFinsuppOfBasisLeft` identifies S ⊗ W with finitely
  supported W-valued coordinates. `coord_extend` applies each leg
  coordinatewise. `coord_comparison` and `coord_inverse` identify the
  two legs in both directions. A compatible pair gives a family of
  compatible pairs supported on the union of the two supports.
  Apply the original inverse coordinatewise, then return to tensors.
  `coord_parameter` gives the two unit multiples with coefficients
  from the basis expansion of s. Multiplication uses the product in S
  as in `coord_mul_tmul`. Pointwise multiplication would lose the
  degree-two term of X times X over ℕ.
- **Flatness.** Over rings take a flat S as R-module. Write the
  pullback as the kernel of (a,b) ↦ f a − g b. Tensoring preserves the
  injection and exactness at A × B by `Module.Flat`. Under
  `TensorProduct.prodRight` the first map has legs u′ and v′, and the
  last map is the difference of f′ and g′ on the two components. This
  proof uses subtraction. It requires no basis or surjectivity onto C.

The same input square glues (a,b) and (b,c) to (a,b,c). The first caller
supplies the infinite monomial basis for R[X]. The second, over ℤ,
supplies flatness of ℚ by localization. Both reuse the commutativity and
original bijectivity proofs and supply zero new multiplication, projection
or inverse laws. Over ℤ[X] the examples check equality of the two
algebra equivalences by proof irrelevance. Maintaining the second proof
costs the exactness argument and two tensor identities, and permits
rationalization without freeness. Each basis still selects specific
coefficients. Equality of algebra maps does not identify those choices.

**Failure without preservation hypotheses.** Pull back both copies of
ℤ → ℤ/2. D consists of pairs of equal parity. After extending to ℤ/2,
both legs kill 1 ⊗ (0,2), but the linear functional (a,b) ↦ (b−a)/2
tensored with ℤ/2 sends it to 1. `ModTwo.not_injective` checks the
failure even though the original comparison is the identity.

## What the external drafts assume

See [recovery](../history/myers/recovery.md) and the extracted
`src/Orbifolds/Intensional/` modules. The archive lists
`FiniteSupportTensorAlgebra`, `FiniteSupportAlgebraSquare`,
`AlgebraPullback` and `FiniteSupportScalarExtension` as pending.
The following is a source comparison, without a new Agda check.

`FiniteSupportTensorAlgebra.Construction` proposes to derive multiplication
from the bilinear universal property with specified pure tensors.
`BasedAlgebras` uses a displayed linear equivalence from the free module
on I to the parameter module. The source takes commutative algebras over
a commutative semiring. `FiniteSupportAlgebraSquare` compares the
algebra map with the same underlying tensor map, including both
projections and the parameter cone. Its pullback uses g b = f a,
the reverse orientation. Set-level path uniqueness accounts for the
equation witness. Lean uses proof irrelevance there.

- `FiniteSupportPullbacks` uses function extensionality for equality of
  functions and support proof uniqueness. Support is the double
  negation of existence of a bounding list. Concatenating bounds under
  double negation suffices to assemble a pair. This step needs neither
  decidable index equality nor double-negation elimination.
- The chosen coordinate construction uses decidable equality for single
  coordinates and erasing repeated indices in sums. `FiniteSupportSums`
  uses propositional double-negation elimination for uniqueness and
  existence of the sum value and additivity. `FiniteSupportUniversal`
  uses it to pass from a bounded-list argument to equality in the
  extension-restriction law. The later tensor modules inherit those
  inputs. They are specific to this derivation.
- Lean's coordinate observations take `DecidableEq` for Mathlib's
  equivalence. `bijective_of_basis` chooses it classically. The ordinary
  finite support and inverse constructions here do not interpret the
  source's double-negated witnesses. Both Lean bijectivity theorems
  depend on classical choice.

For an author-defined interpretation, retain the pure tensor operation
and its universal property, pairing into compatible pairs, and the
ability to recover an inverse homomorphism from an underlying equivalence.
Separate those laws from selected bases, finite sums and the logic used
to obtain them. The two proofs test that separation in Lean. No new
general interpretation interface or change to the #871 trials follows.
