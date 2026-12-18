# Which vertical witnesses belong to a quotient?

The first question about the vertical lift is what it should classify.
For example, a constant family over the fixed point of a rotation has
zero velocity. Giving it a comparison with zero can still record a
quarter turn. Counting that turn as a new vertical vector would confuse
a choice of comparison with a direction.

## A split projection determines the target

Take functors q from A to T, p from T to B and e from B to T with
a specified natural isomorphism σ from p after e to the identity.
The intended readings are double tangent, tangent and base for A, T
and B. The functor q is the tangent of projection and e is zero.

A witness consists of x in A and an isomorphism α from qx to e(p(qx)).
Morphisms commute with the comparisons. In
[VerticalStack](../../Applications/Orbifolds/VerticalStack.lean),
`families` and `modifications` describe this pseudoequalizer on functors
from any test category and on natural transformations.

Require the composite of pα with σ at p(qx) to be the identity.
This keeps the automorphisms of an object that respect its comparison.
It controls the loop chosen **as part of** that comparison.

The equivalence `comparison` identifies this full subcategory with the
categorical pullback of q and e. Indeed a pullback object supplies an
independent b and an isomorphism β from qx to eb. Project β and use σ
to obtain an isomorphism from p(qx) to b. Transporting β back along
that isomorphism gives a normalized witness. On maps the base component
is forced, which gives full faithfulness. This works for categories and
requires no strict choice of splitting.

## A test with isotropy

In [the bundle calculation](../../Examples/VerticalStack.lean) evaluate
the presheaf of principal bundles on X, D × X and D × (D × X).
Here D is the site's infinitesimal line. Restrict the inner line to
zero for q. Restrict the remaining line to zero for p and extend
constantly for e.

Every automorphism of a bundle on X gives a comparison on a constant
double family. Its projected loop is the original automorphism.
Normalization is invariant under isomorphism. Thus one nonidentity
automorphism gives an entire isomorphism class missed by inclusion.
Conversely if all such automorphisms are trivial every comparison is
normalized. This is `essSurj_iff`, a test of the canonical inclusion.
It makes no claim about unrelated abstract equivalences.

The criterion transports across any equivalence of the base bundle
categories by faithfulness in both directions (`transport_iff`).
The regular bundle in `extra_loop` retains a quarter turn. By
[`ThickDescent.comparison`](../../Applications/Orbifolds/ThickDescent.lean)
the obstruction persists on the original groupoid at the thickened
parameter (`moved_obstruction`). This application changes the parameter.
It does not construct a coherent action of bibundles on vertical lifts.

## Tests still to meet

1. Compare two velocities over a common base, using a categorical
   pullback of p with itself, with the normalized target. Construct the
   lift, its inverse up to isomorphism and compatibility with parameter
   restriction. Test a finite action with a fixed point and a varying
   smooth family. Addition, interchange and iterated preservation still
   need coherent comparisons. [Myers, sections 5.4–5.5](https://arxiv.org/pdf/2205.15887#page=47)
   distinguishes the hypotheses for discrete actions and deloopings.
2. Compare actual prolonged bibundles with transport through
   [thick descent](thick-descent.md), including maps and composition.
   For a higher test retain a nonidentity automorphism of an identity
   arrow through a change of presentation. At this level the condition
   on the projected loop needs a specified higher cell and coherence.
3. Compare with the classical tangent of a Lie groupoid on a class of
   admissible squares. [Hepworth, Theorems 2.8–2.9](https://arxiv.org/pdf/0810.0979#page=9)
   gives a classical comparison and a pullback result with representability
   and submersion hypotheses. Identifying our infinitesimal extension
   with that construction is a further theorem.

There is a small control for the third test. The ordinary real zero
fibre of squaring is a singleton. In dual numbers every pure velocity
squares to zero and these exhaust the solutions. The example's `reduced`,
`velocities` and `missed` compute both fibres on set-indexed families
and show the zero velocity misses a solution even at one point.
This rules out recovering that fibre by taking only the reduced point
and its zero velocity. It says nothing against preservation by a
construction that retains nilpotents from the start.
