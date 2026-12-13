# Orbifold coordinates, arrows and tangent tests

These are ordinary Lean comparisons with the external
[Myers reference](../history/myers/README.md). The archive's
`sources.tsv` records external acceptance of `IntegralAffineTransporters`,
`IntegralAffineActions` and `ProperFiniteness`. The source statements are
under `src/Orbifolds/`. The hypotheses matter when comparing a result
in ordinary types to a statement internal to a smooth model.

## A label determines at most one translation

In [IntegralAffine](../../Applications/Orbifolds/IntegralAffine.lean),
fix a source x and a target y. An arrow consists of a translation t, a
label g and an equation saying that translating g's image of x by t
gives y. For a fixed g, injectivity of translation **in t at that image**
suffices to recover the entire arrow from g. Lean's proof irrelevance
identifies the endpoint proofs. The source uses sethood for this step.
No finiteness, faithfulness or group laws enter `labelEmbedding`.

For an integral affine action take the label maps to be the given linear
action on vectors. `integralLabel` works for arbitrary coordinate sets
and arbitrary label maps over a characteristic-zero ring. Integer casts
are injective and addition cancels. A label occurs precisely when the
difference between y and the labelled image lies in the integer lattice.
Equivalently y lies in the translation orbit of the labelled image
(`mem_range_iff_orbit` with local instance `latticeAction`).
Setting y = x gives the stabilizer. The
[checked cases](../../Examples/OrbifoldCoordinates.lean) retain all four
labels of the [ineffective line](../../Examples/SmoothActionGroupoid.lean).
For x = 1/4 and y = 3/4, reflection requires translation by one while
the identity would require 1/2. The half-period example uses the same
general embedding for translations by complex periods. The central
matrix sends 1/2 to −1/2, so exactly one period returns it to 1/2.

`Finite.of_injective` gives ordinary finiteness using classical choice
in Mathlib's range argument. The real examples also inherit choice
through the ring structure on ℝ. The general embedding over a supplied
characteristic-zero ring avoids choice, as does the following bound.
Supply an embedding of labels into Fin n.
`bounded` composes the embeddings. Its domain itself, with identity
surjection, gives the finite span of the Agda definition, and comparing
images gives decidable equality. This construction needs no choice of
representatives and no decision of lattice membership. It does not
extract a chosen numbering from merely asserted finiteness. In
particular this is neither a decision procedure for which labels occur
nor a proof of locally constant stabilizer size or topological properness.

For [#747](https://github.com/VladimirMarko/conaled/issues/747), a further
comparison must identify quotient paths with actual chart arrows under
substitution. The present endpoint equation is in an ordinary type.
Replacing the labels by their image as transformations already fails
the four-loop test before reaching that interpretation.

## The modular line and its periods

[ModularLine](../../Applications/Orbifolds/ModularLine.lean) works over
the ordinary complex numbers. The chart at τ has period subgroup
`LinearMap.range (period τ)`, where the injective integer-linear map
sends (m,n) to mτ+n. For g with rows (a,b) and (c,d), the formula

```text
(cτ+d) · (m(gτ)+n) = (ma+nc)τ + (mb+nd)
```

explains the direction of transport. In `pull_period`, multiplication
by the denominator takes the lattice at gτ **back** to the lattice at τ.
Right multiplication by g on integral rows is invertible. Thus
`mem_lattice_iff` compares membership both ways. The checked S example
sends (m,n) to (n,−m). The forward group action divides the fiber by
cτ+d and uses the inverse coordinate change (`smul_fiber_eq_div`,
`smul_period`). Mathlib's `denom_cocycle_σ` specializes to the untwisted
cocycle since these matrices have determinant one.

The [action functor](../../Applications/Orbifolds/Equivariant.lean)
retains the label on projection. For fixed endpoints, `liftEquiv`
recovers a total arrow from exactly a base arrow and its fiber equation.
By `centralLoop_ne_id` and `centralLoop_lifts_iff`, −I fixes τ but
gives a distinct arrow that lifts from z precisely to −z. In particular
it cannot lift from 1 to 1. Passing to PSL₂(ℤ) would identify these
distinct base arrows. No finiteness assumption is used.

### Comparison with the synthetic quotient

In the [curated reference](../history/myers/README.md), see
`src/Orbifolds/MobiusLatticeCocycle` for the denominator on line loops,
`MobiusStandardLattices` for the transpose on columns, and
`LatticeModuli.q-predicate` for membership. Lean recovers these scalar
and period calculations on standard charts and tracks the actual
arrows of the ordinary action groupoid. A scalar linear equivalence
here does not identify paths of synthetic complex lines.

The Agda proof of `EllipticModuliQuotient.q-is-action-quotient` uses
a Kock field with strict order and ordered ring compatibility. A full
comparison would still have to interpret its line and metric structures,
cover all finite-free lattice objects by charts, classify all chart
identities and justify descent to the torsor quotient with its specified
orbit-to-q triangle. For `EllipticModuliShape`, the shape and universal
cover comparisons also use crisp identity induction at two levels, a
positive-line equivalence and lower and upper real-flatness hypotheses.
None of these comparisons follows from the ordinary arrow calculation.

## The obstruction from the tangent space of a product

[ProductTangent](../../Applications/Orbifolds/ProductTangent.lean) proves
the linear obstruction in the [proposed recognition counterexample](../history/myers/bridge.md#recovering-the-classical-stack).
Fix a set of factors I. At a square-zero probe with algebra ℝ ⊕ V,
a point of the product is an I-indexed family of elements of this algebra.
The fiber at zero is the kernel of coordinatewise augmentation.
`coordinates` identifies this kernel linearly with **all** functions I → V.
For V = ℝ, the family with ε in every coordinate realizes the constant
direction 1 even when I is infinite.

For V = ℝ × ℝ the two generators have zero product as well as zero squares.
The two projections induce an equivalence `axes` with pairs of dual-number
points in the zero fiber. The diagonal sends both generators to ε and
adds the two directions. Sending ε to cε scales a direction by c.
These restrictions use the existing [smooth algebra homomorphisms](../../Applications/AD/SmoothAlgebras.lean).

`linearOfNatural` starts with two ordinary functions on the fibers for
one and two directions. Compatibility with the axes, diagonal and scalings
forces the first function to be linear. For infinite I the coordinate
vectors are independent, so `no_finite_chart` excludes an injective
comparison to any finite product under those hypotheses. The finite
sampling test and the identity on the countable product check both sides
of the size restriction.

For [#890](https://github.com/VladimirMarko/conaled/issues/890) the remaining
geometric step is to lift zero to a chart point and use based étale lifting
to construct the two functions, prove their compatibility and obtain
injectivity. This calculation alone does not construct the higher sheaf
model, prove the reduced predicate for the product, or establish the
positive recognition theorem.
