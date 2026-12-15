# Varying a Weil probe over an open domain

A point of a principal Euclidean open U can carry a nilpotent displacement.
Which functions does a family of such points see? Let S be the existing
[presentation of smooth functions](formal-open-reduction.md)
on U. Let W be a finite-dimensional commutative real algebra augmented
to the reals with nilpotent kernel. The ordinary tensor S ⊗ W realizes
the smooth coproduct. This is the comparison used in
[Benini and Schenkel, equation (3.1)](https://arxiv.org/pdf/1602.00708v2#page=8).

## Two maps out determine one

[SmoothCoproduct](../../SquareKit/SmoothCoproduct.lean) puts the two
lists of generators side by side. Pull the equations of each factor
into its own coordinates and impose both lists. Two smooth maps out
of the factors give a map out of the resulting presentation by pairing
the assignments of the generators. Each list of relations vanishes
under its own assignment. Restriction recovers both maps, and the
assignments determine the map uniquely. The target can be any smooth
algebra, with no presentation or nilpotence requirement.

## Why the ordinary tensor suffices

[WeilTensor](../../SquareKit/WeilTensor.lean) maps a pure tensor s ⊗ w
to the product of the two images in the smooth coproduct. Denote the
right presentation by B. Its algebra is identified with W by
[the chosen coordinates](../../SquareKit/WeilPresentation.lean).

* For surjectivity, extend the augmentation ideal to an ideal I in
  the coproduct. Its powers vanish at the same bound. Replace each
  right generator by its residue and keep each left generator. Smooth
  evaluation at the new tuple lies in the parameter image. The
  [smooth difference identity](../../SquareKit/SmoothQuotient.lean)
  expresses the error as a sum of displacements times smooth coefficients.
  Each displacement lies both in I and in the tensor image. Approximating
  these coefficients modulo Iᵏ therefore gives an approximation modulo
  Iᵏ⁺¹ using only tensor operations. At the nilpotence bound this is exact.
* For injectivity, expand against a basis of B. Evaluate the parameter
  at a real point and leave B untouched, using the coproduct property.
  If the image vanishes, linear independence forces each parameter
  coefficient to vanish at that point. Real points separate smooth
  functions on U. This uses real tests only on S. Testing the whole
  coproduct at real points would lose all nilpotent information.

The equivalence gives both inverse laws. Theorems `parameter` and
`coefficient` identify s ⊗ 1 and 1 ⊗ w with the original maps.
The named structure `smooth` transports the coproduct operations
to the tensor. Theorem `operations` compares these choices explicitly.

## The chart

Augment the right factor and keep the left factor fixed. Modulo I this
map followed by the left inclusion agrees with the identity on both
factors, hence everywhere. This gives the nilpotent difference needed
for a [split formal chart](formal-open-reduction.md).
Theorem `siteProduct` gives the product on the presentation site.
The fully faithful underlying functor reflects this limit. Thus
`product` gives a limiting binary cone in the category of formal
charts. No condition forces the first component of a test arrow to
factor through the reduction of its source.

Run `lake build Examples.WeilTensor`. The [checks](../../Examples/WeilTensor.lean)
recover the parameter and detect the nonzero class y⁶ of the
[rank-15 example](weil-fifteen.md) over any inhabited U. Over the
empty domain the whole algebra collapses, even with a nontrivial probe.

## Restriction and the dual chart

[Base change](../../SquareKit/WeilRestriction.lean) uses the coproduct
against every presented target. This gives the product even in the
ambient presentation site. Changing U with W fixed therefore gives a
pullback there. Pulling back the original covering sieve proves coverage
of the thickened charts. Pasting the two restriction squares identifies
the actual thickened overlap in formal charts.

An arbitrary formal substitution restricts on the zero section to its
reduction. A substitution over a specified map of opens has that map as
its reduction. In the other direction the reduction alone does not
determine the parameter component. For the real dual numbers,
[the comparison](../../SquareKit/WeilDual.lean) sends the generator to ε
and preserves the projection to U. The inverse is determined by those
two requirements. Transporting the old displacement x + ε across this
isomorphism gives the same reduction as x and a distinct arrow.

Run `lake build Examples.WeilRestriction`. The
[controls](../../Examples/WeilRestriction.lean) also use the empty family
and the opens where x and x − 1 are respectively nonzero. Each misses
a point, they cover together and [2 belongs to their overlap](../../Examples/OrdinaryOpenDescent.lean).

## Two axes over an open

A map from the thickening to the ordinary line is a coordinate in
S ⊗ W. Changing W by an algebra map φ acts by id ⊗ φ. Check this
on the parameter inclusion and the coefficient inclusion separately.
[The axis comparison](../../Applications/Orbifolds/WeilAxes.lean) now
applies [flat scalar extension](../../SquareKit/TensorPullback.lean)
over the real field to the square-zero pair. A line family on that
pair is equivalent to two dual families with equal scalar part in S.
Both legs are precomposition with the corresponding formal arrows.
The parameter s goes to the common scalar s on both sides.

This describes represented lines. The mixed coefficient of two
[independent directions](https://github.com/VladimirMarko/conaled/blob/2bb826e65cb3526b13f71bdd6fa40efaffdf4eaa/docs/research/weil-prolongation.md) is extra data.
Coverage alone supplies neither a sheaf comparison for arbitrary
formal targets nor descent of torsors or higher quotient data.
