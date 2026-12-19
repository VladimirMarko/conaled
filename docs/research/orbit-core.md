# What differentiation keeps at a fixed point

For the circle acting on the complex plane, a tangent arrow with label
`(g,a)` sends a velocity `v` at `z` to `g (v + i a z)` at `g z`.
At zero every real speed fixes the zero vector. At one the speed is
recoverable from its effect on the zero vector. Forgetting the speed
before computing isotropy loses exactly the distinction we want to test.

## The two-term complex

The target calculation is the action-groupoid case of the tangent core
complex in [del Hoyo and Ortiz, Proposition 5.1](https://arxiv.org/pdf/1612.09289#page=17).
In [OrbitCore](../../Applications/Orbifolds/OrbitCore.lean),
`differentiated` differentiates rotation and translation curves.
`angular` proves completeness of the label coordinates by differentiating
the constant squared norm. Label multiplication adds the speeds
(`differentiated_product`), so inversion negates them. The source is a
projection. Its vertical space at the unit is the real speed line.

The differential from degree −1 to degree 0 is `anchor z`, sending
`a` to `i a z`. Its kernel gives infinitesimal stabilizers. Its cokernel
identifies velocities related by an arrow over the identity.

| Base | Kernel | Cokernel | Explicit quotient |
|---|---|---|---|
| 0 | ℝ | ℂ | identity |
| z ≠ 0 | 0 | ℝ | real part of v/z |

The degree −1 identity and degree 0 rotation give the chain map
`chain`. The map on the quotient drops the speed by `forget_speed`.
`follow` compares two rotations with their product, including the change
of base index. At zero the full circle still acts by rotation on the
plane. Neither the dimension nor the set of orbit classes encodes this.

## Open presentations

In the [étale construction](etale-principal-realization.md#geometric-tensor-anafunctors-and-stack-maps),
the map from pairs to the recovered tensor is locally a diffeomorphism.
Here even locally we can vary the middle label h freely and compensate
by replacing g with k h⁻¹. The section h = 1 replaces the choice of a
local inverse. The argument therefore starts with the mixed arrow
charts themselves and verifies the quotient tests directly.

Use boundaryless real manifolds in open coordinates. The plane, the
embedded unit circle and their tangent spaces are finite dimensional.
Translate between the charts and arrows by `coordinates`. A Type-sized
open cover is enough for the chart arguments. For a second-countable
total space take countably many patches, as in the
[two-patch example](../../Examples/OrbitCore.lean). Its patches
Re z < 2 and −1 < Re z contain both 0 and 1 in their intersection.

A mixed arrow from patch i to patch j has coordinates (g,z) with
z in i and gz in j. Both conditions are open. Equal atlases give
the presentation itself. Reversing arrows exchanges the two atlases.
The two actions are multiplication on opposite sides. Associativity
gives commutation and `Bridge.principal` and `principal'` give unique
division by multiplication with an inverse. Both projections have
local sections using the identity label in an overlapping chart.

Source is projection on an open product domain. Target becomes source
under (g,z) ↦ (g⁻¹,gz). These are the submersion charts needed to
form the matching pullback. A local diffeomorphism would discard the
free label coordinate. A composable pair has coordinates (g,h,z) with
the additional open condition that hz belongs to the middle patch.
Its composite has coordinates (gh,z). `pairCoordinates` recovers both
arrows and their common point from the triple. `chart_join` says that
composition becomes exactly `productChart` under these equivalences. `Factor.balanced` identifies the
fibres with changes of middle representative. `Factor.descent` gives
unique factorization, `final_topology` tests opens on all pair charts,
and `smooth_quotient` tests smoothness into normed coordinates on
smooth plots. `smooth_descent` combines these tests into existence and
uniqueness for a balanced family on actual factors. Its extension off
each chart plays no role. The local section is (k,z) ↦ (k,1,z) in any middle patch
containing z. Hence the quotient has the mixed arrow charts, with
smoothness tested locally on either side. Both parenthesizations of a
triple give the same label by `Bridge.assoc`, the representative formula
for the balanced associator. No smooth global choice of middle patch
is used.

Differentiating just adds velocities to these open coordinates. Membership
still tests the underlying point. Pair coordinates acquire independent
speeds. `pair_velocity` realizes every admissible pair by actual curves
that remain in the open matching chart near zero. For arbitrary such
curves, `angular` extracts the two speeds and `pair_derivatives` computes
the middle velocity and the derivative of the product. Thus matching
at the middle point forces its velocity without imposing another
condition on the two speeds.
`tangent_join` computes the product, `project_join` recovers the original
one. The smooth label, inverse and action formulas use the circle
embedding and real speed. This gives the chart calculation underlying
[Hepworth's tangent construction](https://arxiv.org/pdf/0810.0979#page=9).
The development works directly with these charts and smooth plots. It
does not construct a general manifold-valued bibundle category or a
comparison functor into the sheaf calculus of [thick descent](thick-descent.md).

## Targets without a global coordinate system

For the universal property use plots into the sigma type of arrows,
including the source and target patches. `ArrowPlot` asks for a smooth
label and source with locally constant patch indices at the test point.
`PairPlot` similarly tests two labels and three patches. Given a plot of
arrows, choose a middle patch containing its source at the test point.
Use this same patch wherever possible and any containing patch elsewhere.
The choice is locally constant near the test point by openness.
`lift_plot` gives an exact lift on the entire parameter type, so testing
an output plot needs no extension off a chart. Conversely multiplication
takes pair plots to arrow plots.

Thus `descend_plots` supplies one unique map into any target type, with
the same test on all patches, parameters and test points. The output
predicate can be smoothness in target charts. In `smooth_inverse` the
target is itself the space of arrows. Inversion exchanges the patch
indices and changes the source by the action. The proof uses the inverse
label and action formulas on ordinary normed-space plots of the tangent
presentation.

## Comparison on families

The [chart construction](../../SquareKit/SheafGroupoidChartTensor.lean)
starts with two full charts of a sheaf groupoid. Restrict the regular
bibundle along both endpoint maps. The section arrow equivalence
`full` transports unique division. A lift of each target object section
gives existence. This sufficient hypothesis is stronger than local
surjectivity. Both actions are inherited from the regular bibundle,
including their restriction equations.

Fix the outside sections. Choose a middle lift of the source and use
the identity there. Descent evaluation identifies the full tensor fibre
with the remaining leg. This gives `balanced`. The formula `product`
uses the balancing relation to replace any pair by the pair through
the chosen lift. The resulting equivalence on fibres sends an arbitrary
pair to its composite. `balanced_triple` uses the existing bibundle
associator on three such representatives.

[OrbitFamilies](../../Applications/Orbifolds/OrbitFamilies.lean) takes
real-point families on the original smooth open site. At a stage U a
section is a function from its real points. Such functions glue because
covering sieves lift every real point. The group acts pointwise on the
plane or on its tangent space. Atlas objects retain the chosen patch at
each point. The atlas projection lifts sections by choosing patches
pointwise. The underlying function sheaves admit nonsmooth families.
The smoothness criterion is an additional test on plots. In particular
the pointwise choice of lifts need not be smooth.

`arrows` identifies families of mixed arrows with actual ambient section
arrows at the specified endpoints. The right action convention reverses
direction. `changes` checks restriction and `compose` checks multiplication.
`left_action` and `right_action` compare the two actions with composition
at their respective ends.
`legs` and `tensorLegs` identify the corresponding bibundle fibres,
`joined` compares tensor representatives with multiplication, and
`tensor_plot` checks the result on plots through the real points. It
applies whenever the two labels and source pass their tests and the
patches are locally fixed. The [examples](../../Examples/OrbitCore.lean)
compare a two-patch refinement with the whole plane, including both
unitors and the associator. Speeds can vary over the parameter.
Different speed functions yield different sections at the origin.
At one the ordinary label is forced to be the identity pointwise.

This comparison concerns real-point families and the stated plot tests.
It does not identify the function sheaf with a represented manifold,
detect nilpotents or prove a comparison on all formal families.

## Two failures of preservation

Compactness of the circle gives `proper_source_target` on the original
presentation. The zero fibre after differentiation projects onto the
whole speed line (`tangent_noncompact`). Properness is unnecessary for
the open-chart calculation and cannot be assumed for the result.

For the pullback of squaring against zero, every real curve in the fibre
is constant. The derivative of squaring at zero admits every velocity.
`square_fibre` separates them using velocity one. Compare the
[dual-number fibre test](../../Examples/VerticalStack.lean).
Extending from open charts to formal stages would require a compatible
extension on maps, preservation of the matching pullbacks and comparison
of their descent and balanced quotient maps. General Lie groupoids,
arbitrary base change and a synthetic realization theorem remain open.
