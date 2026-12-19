# Why tangent addition needs a domain restriction

The [tangent category of exact targets](tangent-stages.md) has a
substantive hypothesis. On the same smooth open site,
[the union of the axes](../../Applications/Orbifolds/Axes.lean)
prevents extension of the usual D-based addition to all sheaves.
Even the unit groupoid on this sheaf suffices.

## Does sheafification supply the missing sum?

Let W be the join of x = 0 and y = 0 inside the product of two scalar
sheaves. Membership allows a local choice of axis. At the real point
every covering sieve contains the identity, by lifting the identity
real point. For a cover on D, pull the cover back to a sieve of
parameters whose entire dual extensions lie in the cover. This sieve
covers the real point by `dualParameterSieve_cover`. Its identity
witness gives the identity of D in the original cover. Applying this to
the membership sieve proves that every W-section at D lies on one axis.

Write ε for the element corresponding to (0,1) under the actual
[dual algebra comparison](formal-circle.md). Then (ε,0) and (0,ε)
have equal restriction at zero. Any sum compatible with the two scalar
projections would have speed one in each coordinate. Every W-section at
D has a zero speed in at least one coordinate, even without fixing its
base. This proves impossibility before associativity or commutativity
enters the question.

The [tests](../../Examples/Axes.lean) use actual exponential sections
at the point via the natural dual-stage comparison. The naturality test
quantifies over scalar maps out of W. Its proof uses only the two
projections. For the discrete presentation, an isomorphism of output
sections in the scalar groupoid implies equality. Allowing comparison up
to such isomorphism therefore gives the same contradiction. This is a
necessary test on the section groupoids, without any strictness assumption
on a proposed comparison.

## Which object is singular?

The equation xy = 0 also describes the two axes on real points.
It admits (ε,ε), because ε² = 0. The sheaf union excludes this
section. Thus replacing the union by the equation changes the question.
The obstruction concerns the usual scalar addition and the specified
prolongation with all scalar probes. It leaves open other tangent functors
and restricted categories. In particular it is compatible with the
[positive torsor example](velocity.md) and with microlinearity conditions
that require gluing compatible infinitesimal directions.
