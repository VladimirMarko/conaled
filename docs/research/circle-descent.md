# A circle family with no global representative

An object can be locally the resting origin and have a rotation as its
transition on every change of frame. Any single global representative
would have identity transitions. At a half-turn the naturality square
of a proposed trivialization would cancel to −1 = 1. In this example
the normalized vertical comparison preserves the twisting and both
independent infinitesimal rotation speeds.

This [test](../../Examples/CircleDescent.lean) uses two independent
kinds of variation. The coefficients change by arbitrary smooth stage
maps. The covers change the frame over a fixed stage. We use the
following small site so that every required descent diagram can be
written explicitly.

## The site and its quotient stacks

Take a discrete group H. Consider its regular orbit U and terminal
orbit 1, with equivariant maps. Use left translations on a right
regular orbit, so composition is multiplication in H. In
[CircleDescent](../../Applications/Orbifolds/CircleDescent.lean)
the category is `WithTerminal (SingleObj H)` with the dense topology.
There is a unique map U → 1 and no map back. For a trivial H take the
formal two-object category as defined, since the two actual orbits
would then coincide. The example uses the nontrivial group of real
rotations, with no topology on this deck group.

* Every covering sieve of U is maximal. Over 1 every covering sieve
  contains U → 1. The sieve it generates is proper and contains every
  arrow with domain U. Adding the identity gives the maximal sieve.
  Thus this one cover refines any finite collection of covers at 1.
* The overlaps are computed using the covering sieve. Each arrow to 1
  is determined by its domain. The category of domains in the proper
  sieve is equivalent to the one-object category of H by `overlapEquiv`.
  This matters for the stackification route in #1496. Its mapping
  theorem requires pullbacks. In `no_common_cone` even a weak pullback
  of U → 1 ← U fails for real rotations. A cone vertex must be U.
  Its invertible first projection forces the same factorization arrow
  for (identity, identity) and (identity, half-turn). The second
  projections then contradict one another. A general mapping theorem
  for this case would need to work with covering sieves without chosen
  pullbacks. The explicit calculation bypasses that requirement.
* At each parameter let Y be an action groupoid. Begin with its
  constant presentation on both objects. A normalized descent datum on
  the proper sieve is an object y of Y and a transition automorphism
  for each h of H preserving identity and composition. We orient
  transitions forward, inverting the usual restriction isomorphisms
  if necessary. A morphism intertwines all these automorphisms. Thus
  the category of data is `SingleObj H ⥤ Y`. The equivalence
  `descentData` identifies this calculation with diagrams on the sieve.

Explicitly the quotient stack has Y on U and this category of data
on 1. Restriction evaluates at the single object. Deck maps act by
identity functors on Y. The comparison between restriction along the
composite U → U → 1 and successive restrictions uses the transition
at that deck map. Its coherence is the functor law, and the
corresponding law on arrows is naturality. Consequently the restriction
to descent data recovers the very diagram we started with. This proves
effective descent on the only proper covering sieve. Maximal sieves
give the ordinary identity comparison. Constant representatives are
fully faithful by `representatives`, and every section has a representative
after restriction. This identifies the stackification in the explicit
sieve model. Lean checks the cover calculations, equivalence of diagram
categories and fully faithful comparison. The identification with the
usual pseudofunctor definition of a stack is the argument above, external
to Lean. We do not construct a Mathlib `IsStack` instance here.

## The two pullbacks

Use Y in turn for the ordinary rotation groupoid, its tangent groupoid,
the doubled one and the strict pair groupoid from
[source lifts](source-lifts.md). The two desired pullbacks on sections
are categories of pairs of diagrams with a **natural isomorphism**
between their projections. A morphism is a pair of transformations
satisfying the square with this isomorphism.

For any small indexing category X, Mathlib's
`CategoricalPullback.functorEquiv` identifies this description with
diagrams into the weak pullback. The two independent matching proofs
and surjections of labels give the equivalences on the atlas. Compose
diagrams with each equivalence to obtain `pairSections` and
`verticalSections`. Their composite through the common strict model
is `mixed`. In particular this works for X the category of H.
`common_lifts` finds strict representatives of both triples on the same
cover. No choice of a globally trivial rotation torsor enters the proof.

These comparisons respect restriction because postcomposition evaluates
at the same object and takes the actual transition arrows to their
images. `mixedOnPairs` recovers the strict vertical comparison and
`compareWitness` compares it with the normalized witness construction.
The [normalized category](vertical-stack.md) requires the projected
loop to be identity. Going from a pullback triple to this category
transports its independently chosen base object along the base
isomorphism. An unrestricted witness with a nonidentity projected loop
cannot be made normal by an isomorphism. The deck transformations are
arrows between witnesses and survive this comparison. The test `still_twisted` excludes isomorphism to the image of
any constant pair. `independent` detects both speed labels and
`free_after` rules out a new automorphism at the free resting point.

## Changing stage and adding velocities

[CircleChange](../../Applications/Orbifolds/CircleChange.lean) acts on
the doubled point, the ordinary point and the base isomorphism. The
map on dual numbers preserves constant coefficients propositionally.
The equality transport correcting the endpoint has identity label.
Thus the comparison arrow really changes by the dual map. Restrict
to strict pairs to get `rawSquare`, then use the counit of normalization
to get `normalSquare`. This supplies the missing input of
`verticalChange`. It compares direct reindexing of a weak pair with
reindexing of its normalized vertical image.

The identity and two-step laws `square_id` and `square_comp` compare
the transformations on strict pairs before normalization. The analogous
addition laws are `sum_id` and `sum_comp`. They use identity labels on
the endpoint transports.

The remaining steps of the paste are also checked. `transfer_comp`
moves a composite across the inverse pair equivalences. Naturality
slides the second square past the first, so the intermediate counit
and its inverse cancel. On the target side `normalizeComp` cancels the
intervening inverse and forward equivalence using the counit, then
applies the comparison for the two raw changes. `convert_comp` checks
this cancellation against a square. The resulting `normal_comp`
combines with the inverse pair calculation via `adjust_comp`.
This gives `natural_comp` on the actual weak pairs, with the normalized
compositor on the right. `add_comp` gives the corresponding law for
direct weak addition. The unit laws use the triangle identities.
`mixed_comp` and `addition_comp` evaluate the transformations on a
section diagram, with `family_paste` testing successive thickenings.
The fixed and free stabilizer tests are repeated after thickening
and descent.

`addOnPairs` compares addition on weak data with fibrewise addition.
`paste` compares the two bracketings of a diagram of triples, using
associativity of velocity addition on objects and of speed multiplication
on arrows. For an arbitrary diagram, `flip_point`
and `flip_arrow` give both coordinates after interchange on the
strict image of a section. The comparison `mixedOnPairs` identifies
that presentation with the descended operation up to isomorphism.
In `flip_speed`, applying canonical interchange to the y
coordinate of a spun speed label sends the surviving slope to the
other slot and keeps the mixed coefficient. Together with the
[coordinate identities](../../Applications/Orbifolds/VerticalAction.lean)
this tests the two projection conventions. It does not prove interchange
for all quotient stacks.

## Scope

The formal stage direction here has only maximal covering sieves.
The nontrivial descent is in the orbit direction. In particular a
transition indexed by a real rotation need not be a smooth function
of that rotation. This test does not yet give descent along arbitrary
covers of smooth stages, the general Lie chart assembly or compatibility
with changes by biprincipal bibundles. It uses the source lift and unique
matching of points and labels for this action. The
[union of the axes](axes.md) still prevents unrestricted tangent addition.
