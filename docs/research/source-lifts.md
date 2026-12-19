# Tangent pullbacks by lifting the comparison arrow

A velocity over a quotient can have automorphisms. Forcing the projection
to be an equivalence, as in the [contracting case](velocity.md), would
lose the circle's independent rotation speeds. A weaker condition suffices.
Given an arrow downstairs and an object over its source, lift the arrow
with that prescribed source. Its target can move.

There are three levels of evidence here. Lean checks the local projection
calculation, local smooth sections through prescribed arrows,
a descent criterion for indexed categories and the complete
comparison of the two action groupoids over each coefficient ring. The
argument assembling Lie charts and completing the two groupoid presentations
is given below outside Lean. The [examples](../../Examples/SourceLifts.lean)
distinguish the constant diagram test of descent from the tests that change
the smooth parameter.

## Why the source matters

Let G be a finite-dimensional Lie groupoid with submersive source s. Write
p for TG → G and q for Tp from TTG to TG. In the following two diagrams
the left leg is respectively p and q, and e is the zero section.

    TG  → G  ← TG
    TTG → TG ← G

For p the source comparison on arrows is

    TG₁ → G₁ ×_{G₀} TG₀,    ξ ↦ (pξ, Ts ξ).

In projection coordinates for s an arrow has coordinates t = (x,y)
and a velocity has coordinates (v,w). The map becomes
(t,v,w) ↦ (t,v). The chart domain restricts t. Its tangent fibres are
whole vector spaces. Thus for **each** arrow and prescribed source velocity
the missing w can be chosen zero in such a chart. No global splitting
of Ts is needed. The map is a surjective submersion. For q differentiate
this very comparison, using preservation of the displayed transverse
pullback. Under the product regrouping the map drops (w,w′). Repeat
at any finite depth. The [Lean calculation](../../Applications/Orbifolds/SourceLifts.lean)
proves surjectivity, the manifold submersion predicate and the Fréchet
derivative identity in that normal form.

There is also an intrinsic check for a smooth submersion s between
manifolds modelled on real normed spaces without boundary. Given an
arrow t, `local_split` produces a map σ smooth on a neighbourhood of
(t,s t). It replaces the source coordinate of a nearby arrow z by y
and keeps its complementary coordinate. Thus σ(z,s z) = z and
s(σ(z,y)) = y locally. Freezing z at t gives `split_through`. The chain
rule gives `lift_velocity` at the original arrow. More generally
`SplitsNear.tangent` prolongs a smooth local section through every
velocity over the base. The test `double_section` iterates this twice.

This argument also applies to the source comparison once it has been
shown submersive. Assembling the global comparison manifold from the
normal form and identifying its tangent with the next comparison
remain external steps using the tangent coordinate changes of
[chart jets](chart-jets.md).

Both strict pullback groupoids exist. The object and arrow projections
of p and q are submersions. For their pullback against any smooth functor
H → B, the new source map factors through the pullback of the source
comparison along an H-arrow with a specified matching source object.
It then projects by a base change of the source of H. Both maps are
submersions, so the new source is submersive. Inversion gives the target.
This also justifies adjoining further tangent factors one at a time.

## From strict representatives to a stack

For F and H with common target, the categorical pullback has triples
(a,b,α) with α an isomorphism Fa → Hb. The strict triples have equality
of endpoints and the corresponding identity transport for α. Between
two strict triples the square on morphisms reduces exactly to equality
of their images after endpoint transport. The inclusion is fully faithful.
Lift α to i from a to a′ with Fa′ = Hb. Then (i,id) compares the given
triple with a strict one. This is `absorb`. Global lifts yield
`strictification`. For a local lift only use this step over its cover.

Now present the groupoids in sheaves with the embedding hypotheses of
[the geometric comparison](chart-jets.md). Work over the category of
sheaves with singleton epimorphism covers, so a family can be handled
by its coproduct. The following verifies the hypotheses of the Lean
criterion mathematically.

1. The source presentation has the strict matching sections in each
   fibre. The target is the stack pullback of the two quotient stacks.
   Its descent is componentwise. Glue the two objects and use descent
   of arrows in the base to glue the comparison and its inverse. The
   square on arrows is local. The natural map from triples of presented
   sections is fully faithful because arrows between represented objects
   are exactly the original arrows, and the base inclusion reflects the
   square. This is the role of `Chart.present` and its full faithfulness.
2. Trivialize the two principal objects over a common refinement. The
   comparison in the target becomes an actual base arrow by the same
   full faithfulness. Pull the local epimorphism of the source comparison
   back along the resulting arrow and prescribed source. This refinement
   gives precisely the lift in `LocalLifts`. Its composite with the
   preceding cover is still a cover.
3. The checked theorem `generate` combines the lift with the strict
   presentation and its comparison triangle. `stackDescent` uses
   [stackification by local cocycles](../../SquareKit/StackificationUniversal.lean)
   to give an equivalence on strong transformations and modifications
   into any stack. Thus when the target is a stack it presents the
   stackification of the strict pullback. If the source is already a
   stack, `stackFibres` gives fibre equivalences with a prestack target.
   A prestack of strict representatives need not itself satisfy descent.

In particular the strict square need not compute a stack pullback
merely because a square of manifolds is transverse. The source lift
addresses the extra isomorphism in the stack pullback. Compare
[Hepworth, §2.4](https://arxiv.org/pdf/0810.0979#page=10) for a tangent
stack theorem with representability and submersion hypotheses. We do
not assume that TG → G induces a representable stack map.

## Which coefficient is zero?

Write a double velocity as x + εb + δc + εδd, with q setting ε to zero.
The vertical pullback along e requires c = 0. Its comparison with
a velocity pair sends (x,b,d) to (x,b,0,d). In a chart change f the
mixed term is df[d] + d²f[c,b]. At c = 0 this is df[d]. The two remaining
velocities transform independently by df. Thus the coordinate operation
and its inverse glue. Apply it to objects and arrows. Naturality for
source, target, units and inverse is immediate from the same calculation.
For multiplication use the two projections of the composable-arrow
pullback, then apply naturality to multiplication. The projections
jointly determine the comparison on its domain.

This yields a groupoid isomorphism between the two strict constructions.
The preceding descent argument gives the quotient comparison. The
[normalized witness result](vertical-stack.md) identifies its second
side with witnesses having identity projected comparison. This condition
removes a chosen base loop without deleting automorphisms of a witness.

For clarity, in the implementation the inner coefficient ring contains
δ and the outer dual variable is ε. Thus forgetting the outer variable
is the projection at the dual stage. To use the convention with Tp
instead, conjugate by the canonical interchange. The checked
[`flip_p` and `flip_m`](../../Applications/Orbifolds/TangentStages.lean)
give the projection and addition identities. Interchange takes the
vertical expression to (x,0,b,d) and leaves d fixed. The two vertical
expressions usually differ.

Under changes of presentation induced by smooth functors these
comparisons commute on strict representatives by the coordinate
calculation. The two addition paths for three velocities agree there
by associativity in each fibre, and the same test gives commutativity
and the unit. Comparisons of operations extend by full faithfulness
on transformations, and two pastes agree if they do so on strict
representatives. To pass along a span of presentation changes inducing
equivalences, use the two naturality squares and cancel those equivalences,
provided the prolonged changes are equivalences too. For coherent
biprincipal actions see [double descent](double-descent.md). This does
not equip every possible choice of higher Morita data with all higher
coherences.

## A circle with actual isotropy

[VerticalAction](../../Applications/Orbifolds/VerticalAction.lean)
uses the [formal rotation action](formal-circle.md). In the lifted
coordinates a label is (g,a) and acts by

    (x,b) ↦ (g x, g (b + a Jx)).

A pair has label (g,a,h), one common rotation and two independent
speeds. The two arrows lift over g by adjoining zero speed. The same
calculation works over dual coefficients. The strict vertical map
extends g constantly in δ and gives it speed a + δh. Its input point
is constant x in δ with velocity b + δd. The target's two velocity
coordinates have speeds a and h separately. Inverting this description
uses the two coefficients of the velocity and the speed. No division
by x occurs.

* `Matching` tests unique matching of points and labels separately.
  `unique_arrow` reconstructs a morphism, including its target equation.
  `covers` absorbs the comparison arrow by lifting its label. The
  equivalences give `vertical` and the comparison on representatives
  `verticalOnPairs`. `successor` adds one slot to any indexed family.
* `mixed_point` and `mixed_label` identify the actual coordinates with
  the synthetic map w. Its slot zero is the mixed slope d and slot one
  the surviving slope b. `mix_change` checks change of smooth algebra
  on both points and labels. `sumNatural` compares addition under
  ring maps for the change on weak pairs transported through strict
  representatives. `reindex` applies the map directly to the two velocities
  and the base arrow. `reindexSquare` compares on strict pairs and
  `changeWeakIso` extends this comparison to all weak pairs. Hence
  `reindexSum` gives naturality for the direct change too.
* `verticalChange` derives a comparison for independently given functors
  on the two weak targets from their squares on a common strict model.
  The thickening example supplies the direct change on pairs. The
  normalized target functor and its strict square are inputs there.
  `descendIso_trans` checks vertical composition of descended comparisons.
  These results leave the construction and coherent pasting of general
  changes by bibundles open. The interchange test is on scalar coordinates.
  The use of conjugation to identify the full groupoid map for Tp is
  part of the external argument.
* The fixed resting point distinguishes every pair of speeds after
  normalization. At the resting point x = (1,0) the automorphism is
  forced to be the identity. A half-turn inserted as a comparison at
  zero violates normalization and cannot even be isomorphic to a normal
  witness.
* `maps` applies the stack theorem to constant diagrams on any small
  site with pullbacks, using the identity cover. It tests the interface,
  including transformations. It does not construct the varying
  pseudofunctor of circle torsors. The general Lie assembly above and
  its compatibility with the repository's specific bibundle comparisons
  remain outside this Lean result. The [sheaf union](axes.md) still
  obstructs natural addition without restrictions on the objects.
