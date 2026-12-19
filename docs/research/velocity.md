# Two velocities over a fixed point

The [normalization theorem](vertical-stack.md) determines the target of
the vertical lift. Can a pair of paths with an identification of their
base points determine an object of that target?

## A class where whole torsors glue

Take the groupoid of torsors for a locally constant group sheaf on
the smooth open site. This tests the quotient of a point by a discrete
group, with arbitrary sheaves X as parameters. Write p for restriction
at zero, e for extension along projection, and q for setting the inner
coordinate of D × (D × X) to zero.

In [Velocity](../../Applications/Orbifolds/Velocity.lean) the sufficient
hypothesis is contraction along D, including on arrows. The
[parameter torsor equivalence](../../SquareKit/SmoothTorsorParameters.lean)
supplies it at X and D × X. Setting both coordinates to zero in
either order gives the same functor. Cancellation against p therefore
proves q is an equivalence.

* The source is the categorical pullback of p with itself. It retains
  the isomorphism between the two restrictions. Project to the second
  path and restrict it to zero.
* In the pullback of q along e, insert that base torsor as a constant
  double family with the identity comparison. The second projection
  recovers the base torsor.
* Both second projections are equivalences. In general a map on the
  second coordinate forces the first by conjugation with the two gluing
  isomorphisms and full faithfulness of the first leg. Essential
  surjectivity supplies a lift of each second object.
* Compose with normalization to obtain `classify`, including the inverse
  and the two recovery isomorphisms. Thus choosing the second path costs
  no information in this class.

The [fixed-point example](../../Examples/Velocity.lean) takes the
quarter-turn group. The comparison still distinguishes its generator
from the identity. This is compatible with the failure of the
unrestricted witness test in [the previous example](../../Examples/VerticalStack.lean).
An automorphism of the underlying torsor survives. An independent loop
in the comparison would be extra data.

## A class where the mixed term matters

For the additive group test the translations of the regular object.
An arbitrary parameter can carry varying coefficients. Two affine
expansions express a double family uniquely as

    a + b u + (c + d u) v

where u is the inner variable. Setting u to zero leaves a constant
family exactly when c vanishes. The vertical translations therefore
correspond to the paths a + b u and a + d u with common base a.
The second direction enters the double family as d u v. The proof
uses the actual zero and projection maps, and checks composition of
the translations and substitution of parameters. The argument only
classifies arrows of the given regular object. Descent for arbitrary
additive torsors remains separate.

## Scope

Contraction gives the two gluing comparisons in a particularly
restrictive case. The scalar calculation illustrates why contraction
cannot be required of a general quotient. Extending the argument
requires compatible gluing on objects and maps through both shapes,
with descent for local choices. Addition of stabilizer translations
is distinct from addition of velocities of an arbitrary stack.
Neither this argument nor iteration of the contraction alone supplies
all the flip, addition and preservation coherences for such stacks.

For a restriction and for a composite, the two routes in the pullback
presentation have equal projections to base torsors (`read_insert`,
`read_pull`, `read_raw`). Full faithfulness lifts the identity comparison
uniquely. The comparison is stated before the final normalization
equivalence. We do not construct a global tangent pseudofunctor here.

[Restriction coherence](../../Applications/Orbifolds/VelocityRestriction.lean)
uses the identity on the base explicitly. The map over a base equality
is unique by faithfulness. Both successive comparisons, including the
comparison of repeated restriction with restriction along a composite,
lie over such equalities. Hence their paste agrees with the direct map.
For normalized witnesses, `pullNormal` passes through the pullback
presentation. The inverse counit inserts the intervening change of
presentation in `normalized`.

The order in `bind a b d` is the retained slope b followed by the
mixed slope d. The [ordinary arc test](../../Examples/VerticalFamilies.lean)
stores the mixed path first in `pairAt b d`. After this transposition
`ordinary` identifies the actual four real coefficients at base one.
In `varies` the mixed coefficient is the identity on the scalar sheaf.
Evaluation at one separates it from the zero coefficient.
