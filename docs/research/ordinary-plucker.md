# Six charts of the integral Plücker quadric

The [ordinary comparison](https://github.com/VladimirMarko/conaled/issues/1400)
uses the same signed equation on the cone and in each normalized ring

    p12 p34 − p13 p24 + p14 p23 = 0.

All chart names below are in `Applications.Matroid.PluckerCharts.Ordinary`.
The [examples](../../Examples/PluckerOrdinary.lean) run over rings with zero
divisors. No argument cancels a coordinate before it becomes a unit.

## From integral equations to the scheme

[PluckerQuadric](../../Applications/Geometry/PluckerQuadric.lean) grades the
polynomial quotient by total degree and takes its Proj. The six variables
generate the algebra, so their standard opens cover. In
[PluckerAway](../../Applications/Geometry/PluckerAway.lean), `chartEquiv j`
takes the class of coordinate i to the degree-zero fraction xᵢ/xⱼ. The
inverse specializes xⱼ to one. Surjectivity follows by scaling a homogeneous
numerator by the corresponding power of xⱼ in the localization. This
also accounts for fractions of degrees above one.

[PluckerOrdinaryOverlap](../../Applications/Geometry/PluckerOrdinaryOverlap.lean)
identifies the universal ring of a band overlap with the degree-zero ring
for xⱼxₖ. Under that identification, `changePivot j k` takes coordinates
in the k frame to their expressions in the j frame. Multiplication by
the unit xₖ/xⱼ recovers the j coordinates. The proof of
`transition_comparison` extends this equality to the whole ring by the
two universal properties. `geometric_comparison` uses global functions of
the affine band map. The existing inverse, restriction and triple laws
pass through the universal ring functor.

[PluckerOrdinaryGlue](../../Applications/Geometry/PluckerOrdinaryGlue.lean)
uses the chart isomorphisms to realize an open cover of Proj by the six
integral spectra. The preimage of patch k in chart j is the ordinary
principal open of its kth coordinate. `overlap_pullback` identifies the
two legs of the scheme pullback with restriction and restriction after
the extended transition. Thus gluing the open cover imposes exactly the
specified identifications. `comparison.hom` and `comparison.inv` compare
the glued scheme and Proj in both directions. `comparison_chart` fixes
the forward comparison on every chart. `overComparison` lifts the
isomorphism over Spec ℤ by terminality.

## What the line remembers

[PluckerSections](../../Applications/Geometry/PluckerSections.lean)
evaluates functions on any scheme mapping into two charts. Factoring
through the pullback proves the ratio law on all subopens. Consequently
the kth coefficient in the j frame gives a unit, with inverse the jth
coefficient in the k frame. Taking a third coordinate proves the cocycle.

[RingLine](../../Applications/Geometry/RingLine.lean) uses the right adjoint
from rings to bands to preserve the sheaf condition. Existing unit-cocycle
descent supplies a sheaf of compatible families. Pointwise addition and
scalar multiplication make its sections modules. Restriction is semilinear
and each frame is a linear equivalence. This presents a locally free
rank-one sheaf directly through its sections and restrictions.

[PluckerOrdinaryLine](../../Applications/Geometry/PluckerOrdinaryLine.lean)
applies this construction on the quadric. The ith global section has
coefficient xᵢ/xⱼ in frame j. The pivot section has coefficient one there,
and the degree-two signed relation holds in every covering frame.
Evaluation on Spec R recovers both the polynomial and the band chart point
comparisons. Ring maps act by postcomposition.

In the ℤ/4 test, the tuple in order 12, 13, 14, 23, 24, 34 is
(1, 3, 2, 1, 1, 1). Changing to pivot 13 sends the old pivot to 3 and
keeps the square-zero element 2. In the split test the first two sections
are complementary idempotents. Their sum is one, yet each vanishes on
one factor. This rules out a single universal coordinate as frame even
though the split test line itself is free.

The argument applies to this rank-two four-label atlas. General base
extension of band schemes, all ranks and comparison of full family
functors remain with [#738](https://github.com/VladimirMarko/conaled/issues/738).
