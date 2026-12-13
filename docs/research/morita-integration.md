# Integration across étale presentations

## Inputs and scope

Use the [native bibundle calculus](etale-principal-realization.md) for
finite-dimensional boundaryless real manifolds. For orbifolds take proper
étale presentations, with properness of the paired source and target map.
The [integration proof](../../SquareKit/NativeMoritaIntegral.lean) also
works without properness once the following data are supplied.

* Use Borel measures for the object densities. For each arrow require
  equality of masses of corresponding measurable sets on a neighborhood
  where both source and target are injective. This is the local change of
  variables law, including any Jacobian in the density.
* On a biprincipal bibundle require a measure on its total space whose
  local masses on injective neighborhoods are given by each base density
  (`Pulls`). Thus each local lift of a Borel set gets its full mass.
  The comparison of normalized orbit measures is a conclusion.
* For the local-to-countable step take second countable standard Borel
  arrow or total spaces with measurable opens and countably separated
  bases. Hausdorff second countable manifolds with their Borel structures
  are the intended case. The geometric calculus also admits non-Hausdorff
  examples and merely right-principal bundles. Its hypotheses alone do
  not supply this measure theory or left principality.
* Supply a nonnegative measurable cutoff on each object space. At every
  object the sum of its target values over outgoing arrows must be one.
  No support restriction is needed for the nonnegative integral, which
  can be infinite. For signed real observables require integrability with
  one weighted measure. General existence of smooth cutoffs with support
  proper over the orbit space is a separate question.

## Comparison

[Local.charts](../../SquareKit/EtaleIntegral.lean) intersects the two
pullback neighborhoods via `local_of_pulls` when given a common density,
then disjointifies a countable cover. Each restricted anchor is a measurable
embedding. On each piece both comaps agree. Summing their images in the
total space gives equal counting pullbacks (`pull_eq`). The integral of a
nonnegative test against either pullback is its fiber sum integrated on
the corresponding base. Extension by zero and the nonnegative integral
of a countable sum justify this step, including empty fibers. This formula
also makes the result independent of the partition.

For arrows, inversion turns outgoing normalization into incoming
normalization. For a bibundle, each principal action bijects the relevant
arrow fiber with the opposite anchor fiber. Thus a cutoff pulled back from
one base sums to one over the other base's fibers. Weighting the common
measure by that cutoff and pushing forward recovers the other base
measure (`recover_bases`). To compare observables, integrate their common
value times **both** cutoffs and sum first over either fiber. Applying
this to all nonnegative tests of the value proves equality of pushforward
measures. Use `real_of_map` for integrability transfer and signed equality.

The native identity units detect equality for invariant observables.
On the actual tensor quotient, matching along successive bibundles gives
matching on the composite by surjectivity. Conversely, pulling agreement
back to all raw pairs determines the middle observable. Its measurability
descends along the countably charted surjection. Applying the two
comparisons cancels the middle law for any supplied middle cutoff. This
argument needs no measurable choice of section or analytic data on the
recovered quotient.

## Tests

* [The Čech atlas](../../Examples/EtaleIntegral.lean) uses (0,2) and (1,3).
  The paired arrow map is a closed embedding. Each preference takes its
  preferred lift where available and the other elsewhere. At 1 only the
  first lift exists, at 2 only the second. The weighted law for any cutoff
  is Lebesgue measure restricted to (0,3). Counting both charts gives
  twice the positive mass of (5/4,7/4), whose closure lies in the overlap.
* [Finite and native comparisons](../../Examples/MoritaIntegral.lean)
  recover the full group divisor even on a point. The constant cutoff
  gives the [finite quotient measure](../../SquareKit/FiniteQuotientIntegral.lean),
  and the two principal-cover formulas recover the
  [finite comparison](../../SquareKit/FiniteQuotientComparison.lean).
  The native client `finite_bibundle` identifies both anchors with the
  finite covers, recovers each base from the common measure and uses
  `bibundle_map` on their orbit equivalence. The earlier pushforward
  identities also hold for arbitrary common measures.
  Local pullback compatibility is stronger. A coarse orbit bijection alone
  does not check either density scaling or multiplicities.

## Positive-dimensional fibers

For a Lie groupoid over M let A be the kernel of the source differential
at the units. The transverse density line is D(A*) ⊗ D(TM). The first
factor is canonically trivial in the étale case. In general one must
transport this line through the vertical tangent sequences on the
bibundle. A positive density on A gives invariant fiber measures and
pairs with the transverse density to give an object density. See
[Crainic and Mestre, Measures on differentiable stacks, §§4–5](https://arxiv.org/pdf/1603.01673).

A general comparison needs smooth submersion and balanced quotient
geometry, measurable fiber integration, a change of variables law for
the Haar systems, and support or integrability sufficient for the two
orders of integration. Normalization becomes a fiber integral. Changing
the auxiliary Haar density must preserve the transverse integral.
Even a free circle action has nondiscrete fibers, so a countable cover by
injective sheets cannot perform that step.
