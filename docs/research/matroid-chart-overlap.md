# Localized Plücker chart transitions

`Applications/Matroid/PluckerChartOverlap.lean` constructs overlaps of the six
normalized rank-two, four-label charts from `PluckerCharts.lean`. Its targets
are arbitrary bands. Only the selected denominator coordinates must be units;
other coordinates can be zero or nonunits.

The overlap algebra for charts j and k is the actual band localization of chart
j at the powers of coordinate k. Its Hom equivalence recovers independently
specified normalized chart points with a unit k-coordinate. This equivalence
combines the presentation and localization universal properties and permits an
independent target universe.

The transition sends each coordinate qᵢ to qᵢ/qₖ. Scaling the formal quadric by
the square of the inverse unit proves that the result satisfies the relation.
The transition is a coefficient Hom between the localized bands, obtained by
representing this natural operation on points. Its coordinate formula and both
inverse laws are proved. The argument does not use cancellation for arbitrary
coefficients, a field structure, or a support-preservation premise.

A triple overlap is a second actual localization. Rotating the three chart
indices produces ratio maps whose threefold composite is the identity. These
maps restrict the pair transitions through the constructed pair-to-triple maps.
The point operations and both Hom equivalences commute with every coefficient
Hom. Their evaluation laws express this compatibility for the represented maps.

`Examples/MatroidChartOverlap.lean` evaluates a rational transition at parameter
2, obtaining coordinate 1/2, and checks the pair and triple composites through
the public maps. It also retains a noncancellative Z/4 target and the trivial
Z/1 target. An integral overlap mapped to Z/2 loses a nonzero numerator while
its denominator remains a unit; the transition still commutes with this map.

This completes the overlap portion of #778. It does not construct the
homogeneous grading or identify degree-zero localization with normalization.
The full field adapter, separation of the invertible scale in full homogeneous
localization, ordinary chart-ring computations, and independent positive
ordered-blue chart comparison remain under #778. Global generalized geometry,
invertible-sheaf families, arbitrary finite rank and ground sets, and universal
pasture/foundation comparisons remain under #738.
