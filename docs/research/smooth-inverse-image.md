# When does smooth-site restriction have a geometric inverse image?

Work on the full category of smooth finitely presented schemes over each
base with the ordinary Nisnevich topology. For a map b from T to S with S
qcqs, [restriction](../../Applications/Geometry/Nisnevich/Restriction.lean)
takes a sheaf on T to the sheaf on S evaluated at the base-changed tests.
Its left adjoint **can fail to preserve an equalizer**, even for a closed
rational point in an affine line.

## Smooth finitely presented changes

Suppose both bases are qcqs and b is smooth, quasi-compact and
quasi-separated. [`siteAdjunction`](../../Applications/Geometry/Nisnevich/InverseImage.lean)
uses Mathlib's adjunction on categories of objects over a base.
Postcomposition sends a test over T to the same scheme over S. It preserves
the empty test and the underlying distinguished squares. The excision test
over T therefore proves continuity.

| On tests | By precomposition on sheaves | Direction on sheaves |
|---|---|---|
| Postcompose with b | Inverse image | S to T |
| Pull back along b | Direct image, `restrictSheaf` | T to S |

Both site functors are continuous. The continuous adjunction gives
`geometric` for type-valued sheaves in any section universe. Limits are
calculated in presheaves. In the universe of site objects, `kanComparison`
identifies this inverse image with left Kan extension followed by
sheafification. Mathlib's Sites/Pullback construction gives that adjunction
without requiring representable flatness. Its sufficient flatness criterion
for left exactness on small sites is unnecessary here.

The [examples](../../Examples/NisnevichInverseImage.lean) compose the
projection of the affine line over ℚ with the inclusion of the complement
of 1. The proposition that a test lies in that open fails on the identity
test and becomes true everywhere on the open. In general `transport_overOpen`
computes the inverse open. For the quadratic Nisnevich cover we form the
coproduct of the two sheafified representables. Each covering arrow
supplies its own witness over the canonical section of the line.
`localImage_iff` transports the resulting existential along the projection.
The proof only needs witnesses on the covering sieve.

These calculations use the [predicate layer](regular-transport.md)
directly. The site has objects in universe u+1 and arrows in u. The
small-site syntax comparison still needs a change of presentation or
more general indexing universes.

## The closed point

Take S to be the affine line over ℚ and b the origin. In the relative
affine line over S compare the graphs of the coordinate and zero.
[The calculation](../../Applications/Geometry/Nisnevich/ClosedPoint.lean)
has three steps.

1. Any equalizing smooth test factors through the origin. The image of a
   nonempty smooth test is open and contains the generic point, which is
   outside the origin because the polynomial variable is nonzero.
   Thus the empty scheme gives the equalizer **among smooth tests**.
2. [Lifted Yoneda followed by sheafification](../../SquareKit/SheafifiedRepresentable.lean)
   preserves that equalizer. Its vertex is initial, since every sheaf
   has exactly one section on the empty test. The comparison with base
   change is natural in the test. Uniqueness of the left adjoint removes
   an intermediate sheafification, then left Kan extension takes the
   lifted representable to the representable of the base change.
   This argument needs no subcanonicity assumption.
3. The pulled-back maps agree and their source is nonempty. If the left
   adjoint preserved this equalizer, the identity of the new source would
   factor through the image of the initial object. Evaluating this against
   the bottom predicate would give an empty cover of a nonempty test.
   [Point lifting](../../Applications/Geometry/Nisnevich/Support.lean) excludes it.

Any other left adjoint to the same restriction is naturally isomorphic
to this one. Changing the choice of left adjoint cannot repair the failure.
The result gives a sufficient class and a counterexample. A classification
of all admissible maps remains open.

For [#1332](https://github.com/VladimirMarko/conaled/issues/1332), the reusable
part is the adjunction of continuous functors and the comparison of local
images. An atlas refinement and a prolongation on a different site still
need their own comparison and proof about that site's covers. Nothing
here establishes descent of higher morphisms.
