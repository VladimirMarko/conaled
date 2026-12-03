# Field-like points of the normalized charts

`PluckerCharts.FieldChart.normalizedEquiv` compares every normalized chart with
an independently specified normalized strong `PluckerCoordinates` on the four
labels. Its coefficients have `CommGroupWithZero`, `Band` and `Tract` instances
for the same null predicate. A band supplies a tract via `tractOfBand`; the
comparison proves that the band's negative of one agrees with the tract's
chosen epsilon. The all-band chart construction keeps its original hypotheses.

The six increasing pairs extend to all ordered pairs by the epsilon sign,
with zero on repetitions. The single quadric supplies every native strong
rank-two Grassmann–Plücker relation. The proof treats repeated labels through
the opposite-pair law and rotates distinct labels to zero, leaving six orders
of the other labels. The reverse implication extracts the quadric from the
native strong relation. Evaluation on the increasing pairs proves both inverse
laws and determines the whole alternating coordinate system.

`coordinates_map`, `normalizedEquiv_natural` and `projective_map` connect the
adapter to the existing coefficient maps. `projective_injective` shows that
equal projective classes of points normalized in the same chart are equal:
the normalized coordinate forces the comparison scalar to be one. This does
not identify projective scaling with independent rescaling of each label.

For fields, `subspace` uses the existing strong-coordinate/subspace equivalence.
`subspace_injective` gives faithful normalized recovery, and `subspace_map`
uses the existing scalar-extension operation. `grassmannian` retains that row
subspace in the native quotient-rank Grassmannian; in this case the quotient
rank is `4-2=2`. These maps do not claim that one affine chart covers every
Grassmannian point.

The examples recover every ordered minor of the existing rational family,
distinguish parameters 2 and 3 as subspaces, and exercise the inverse normalized
comparison. A single nonzero pair retains loop coordinates. The characteristic-2
example has equal reversed nonzero coordinates and vanishing repetitions.
The Krasner example has three nonzero quadric summands and follows coefficient
naturality; it also recovers the erasure of the rational parameter. Rational-to-real scalar extension and the native row-submodule
observation use the public comparison maps.

#778 still requires homogeneous grading and the actual degree-zero localization
comparison, invertible-scale separation, and independent positive ordered-blue
chart/localization comparison. Full #738 geometry, invertible-sheaf families,
finite ranks and grounds, and universal pasture/foundation contracts remain.
