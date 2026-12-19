# Recovering angular speed from the formal circle

For [#1491](https://github.com/VladimirMarko/conaled/issues/1491), start with
the equation of the circle and the ordinary rotation of the plane. The
comparison with [classical differentiation](orbit-core.md) takes place
*after* solving the equations over the extended algebra.

## Where the speed comes from

[FormalCircle](../../Applications/Orbifolds/FormalCircle.lean) uses the
product of two scalar sheaves and the equalizer of squared radius and
constant one on the smooth open site. Rotation is a morphism from the
product of this locus and the plane to the plane. At any presentation
with algebra R, sections of the exponential by D are sections at the
actual dual presentation. Transport its algebra to R[ε]/(ε²).

Write the extended rotation as (x + εu, y + εv). Its equation gives

    x² + y² = 1,    xu + yv = 0.

The second equality uses cancellation of 2 in a real algebra. Put
a = xv − yu. Then (u,v) = (−ay,ax), uniquely, even with nilpotents
already in R. This is the inverse calculation in `angular`. Under
multiplication speeds add, the unit has speed zero and inversion negates
speed. For a plane vector z + εw the target has coefficients

    (g z, g (w + a Jz)),    J(x,y) = (−y,x).

The source forgets the rotation. The identities `rotations_natural` and
`planes_natural` compare restriction in both coordinates. In particular
`infinitesimal_natural` works directly on exponential sections, and
`action_sections` evaluates the sheaf motion on the two corresponding
dual sections.

## Patches and division

[CircleCharts](../../Applications/Orbifolds/CircleCharts.lean) uses
Re z < 2 and −1 < Re z. Test these inequalities at every real point
of the stage. Applying a smooth function positive exactly on a positive
argument to 2 − Re z and 1 + Re z gives a principal cover. Inverting
each window puts the restricted section in the indicated patch.
A stage can need both patches. Real points factor uniquely through
the zero section of a dual extension, so membership depends only on
the base. Coordinates and arrows still use the full algebra.

For fixed outer indices i,k and middle index j the matching object is
the subtype of a pair of chart arrows with equal middle endpoint.
The equivalence transports each projection separately. Equality in
the tangent plane includes the middle velocity. For labels g,h in travel
order the composite has label hg. Two such representatives at the same
source have equal composite exactly when a unique middle change u takes
g to g′ and h′u = h. Indeed u = g′g⁻¹ transports the middle point too.
This calculation allows different middle charts and retains isotropy.

Inserting the identity in chart i splits composition. Consequently every
balanced observation on all middle choices descends uniquely to an
observation on the outside arrows. `after_descent` compares the induced
functions using this uniqueness. This is a stagewise quotient at fixed
outside indices. A global gluing or stackification theorem would require
additional descent data.

## Independent checks

At the stage free on no generators, evaluation identifies the scalar
algebra with ℝ. The resulting equivalence `atPoint` compares extended
arrows with the classical tangent action. The [tests](../../Examples/FormalCircle.lean)
include the following.

* `agrees` compares the formal output with the derivative along an
  exponential rotation and a straight line for every formal label.
  `invisible` separates speeds zero and one over the identity despite
  agreement at **every** real point of the dual stage.
* At zero every speed over the identity fixes the zero velocity.
  Away from zero `normal` passes to the real quotient by the image of
  the anchor. At 1 the radial class survives.
* `move` transfers a speed between factors while switching the middle
  chart. `descended` compares the speed read after descent.
* The ordinary zero fibre of squaring admits only the zero curve,
  although the linearized equation allows velocity one. This control
  rules out extrapolating the matching calculation to all classical
  pullbacks.

To iterate, use the first comparison at a dual parameter stage and
restrict along the dual of each parameter map. The test `twice` checks
both legs and the middle equation there. A comparison with
[twice-prolonged transport](prolong-action.md) would also have to
identify the two direction choices, their interchange, and the induced
maps on balanced tensors compatibly with actions, units and composition.
The [stage tangent laws](tangent-stages.md) alone do not supply this
identification for presented stacks.
