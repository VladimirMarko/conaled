# Integral rings of the six normalized charts

`Applications.Matroid.PluckerCharts.IntegralChart` independently constructs
`ℤ[q12,q13,q14,q23,q24,q34] / (qj - 1, q12*q34 - q13*q24 + q14*q23)`
for each of the six chart indices. `homEquiv` identifies ring homomorphisms out
of this quotient with the normalized chart points already specified by the
band equations. Both inverse laws come from evaluation and generation by the
coordinate classes. `homEquiv_natural` identifies coefficient change with
postcomposition, without assuming that nonzero coordinates remain nonzero.
The target may be any commutative ring, including the trivial ring.

`universalRingEquiv` compares this polynomial quotient with
`UniversalRing.Extension (PluckerCharts.Algebra j)`. Its forward map sends each
band coordinate to the corresponding polynomial class. Its inverse evaluates
the polynomial generators at the universal ring's coordinate images. The two
proved universal properties establish the inverse laws.

For chart 12, `fourRingEquiv` identifies the quotient with the actual polynomial
ring `MvPolynomial (Fin 4) ℤ`. The coordinates 13, 14, 23, and 24 are free;
coordinate 12 is one, and coordinate 34 is `q13*q24 - q14*q23`.
`fourRingEquiv_coordinate` gives all six formulas.

`Examples.MatroidChartRing` connects these comparisons to the integral family,
the rational minor `a-1`, reduction modulo 2, a nonzero nilpotent coordinate
modulo 4, and the trivial target. The second-chart example recovers the same
reciprocal `1/2` as the localized band transition.

This completes the ordinary chart-ring component of #778. The field
Grassmannian adapter, homogeneous grading and degree-zero normalization,
invertible-scale separation, and independent positive ordered-blue chart
comparison remain. The global moduli construction and the broader families,
arbitrary-rank, and pasture requirements of #738 also remain.
