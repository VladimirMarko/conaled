# Which second derivatives do two axes see?

Take a displacement ε + η with ε² = η² = 0. If the directions are
independent, squaring gives 2εη. If every pair of directions multiplies
to zero, squaring gives zero. Both calculations have the same restriction
to each axis. This matters when using infinitesimal tests to compare
smooth charts.

## Restriction and extension

[MixedProbe](../../Applications/Orbifolds/MixedProbe.lean) uses the real
dual numbers twice. Write a line coordinate as

    x + uε + vη + wεη.

The inner dual number has components x and u. The outer coefficient
has components v and w. The augmentation ideal has cube zero. The
algebra map `forget` retains x, u and v, killing precisely the multiples
of εη. This is the square-zero pair of
[FormalTangents](../../Applications/Orbifolds/FormalTangents.lean),
where the two axis projections exhibit a pullback over the real numbers.
The coefficient w can be chosen freely over each compatible pair.

The [presentation comparison](../../SquareKit/WeilPresentation.lean)
turns the quotient map around. The inclusion `includeAxes` goes from
the square-zero chart to the independent chart. Restricting a map
to the line along that inclusion computes `forget`. Theorem
`restrictions` detects equality on the smaller chart by its two axes,
and `extensions` proves existence and uniqueness of an extension once
w is given. Theorem `smooth` applies naturality of
[finite Taylor evaluation](../../SquareKit/SmoothNilpotent.lean) to
this quotient, so smooth operations commute with the restriction.

Run `lake build Examples.MixedProbe` for the
[checks](../../Examples/MixedProbe.lean). The line coordinates zero
and εη are distinct maps on the independent probe that agree on both
axes. The square of the sum tests the coefficient 2 directly.

## Why distinguish the probes?

[Myers, Lemma 4.2.15](https://arxiv.org/pdf/2205.15887v1#page=35)
uses the pair with every product zero for infinitesimal gluing.
The [based lift obstruction](formal-open-reduction.md) uses this
pair to force linearity. For higher differentiation one wants to
retain the product instead. [Kolář, Michor and Slovák, §§35.17–18](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=310)
describe iteration of Weil functors by tensor product. For the
[ordered holes comparison](mcbride.md), ε and η distinguish two
directions even when both vary the same input coordinate.

## Smooth composition

[MixedEvaluation](../../Applications/AD/MixedEvaluation.lean) compares
smooth evaluation with the [twice lifted tangent map](../../Applications/AD/SecondOrder.lean).
Let f be a smooth operation on n real inputs with one real output.
For inputs x + εu + ηv + εηw, the four coefficients are

    f(x), Df(x)u, Df(x)v, D²f(x)[u,v] + Df(x)w.

The comparison starts with the evaluation of the actual augmented
algebra. Uniqueness identifies it with two applications of
[dual extension](../../SquareKit/SmoothDualExtension.lean). Expanding
the outer differential gives a sum of products. Differentiating each
partial derivative in direction u and summing against v gives the
Hessian term. The twice lifted tangent evaluates the directions in
the other order. Smoothness gives the symmetry needed for agreement.

Theorem `compose` allows substitution before or after evaluation.
For a composite g ∘ f the mixed coefficient therefore has the terms

    D²g(f(x))[Df(x)u,Df(x)v] + Dg(f(x))(D²f(x)[u,v] + Df(x)w).

When w is zero these are the two partitions of the direction labels.
They may visit the same input coordinate. A diagonal quadratic jet
with stored coefficient a takes u = v and w = 2a. Theorem `diagonal`
then recovers twice the stored quadratic output in the mixed slot.

Run `lake build Examples.MixedEvaluation`. The [square test](../../Examples/MixedEvaluation.lean)
uses x = 3, u = v = 1 and w = 2. The mixed output is 2 + 12 = 14.
At zero with w = 0 it is 2, while multiplying independent coordinates
ε and η yields 1 in that slot. A nullary constant yields zero.

These are second-order results. [The comparison over opens](https://github.com/VladimirMarko/conaled/issues/897)
also requires both injections, restriction to overlaps and substitutions
mixing ordinary and nilpotent coordinates. The calculation here is over
a point. It establishes neither the comparison over opens nor
[quotient descent or the stronger Myers assumptions](../history/myers/bridge.md).
