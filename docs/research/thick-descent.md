# Principal bundles over two infinitesimal parameters

Let H X = D × (D × X) on the smooth open site and let R be its right
adjoint, twice the dual extension. For any ordinary groupoid G in these
sheaves, [comparison](../../Applications/Orbifolds/ThickDescent.lean)
is an equivalence of categories

    Principal(RG, X) ≌ Principal(G, H X).

Both directions come from strong transformations. A change of parameter
therefore acts on the comparison by a specified natural isomorphism.

## Why the two directions exist

[ProlongGroupoid](../../Applications/Orbifolds/ProlongGroupoid.lean)
uses R on objects and arrows. For composition, transpose the two arrows
of a composable pair, pair them in the original pullback, and transpose
back. Evaluation preserves both endpoints, units, inverses and
composition. It is fully faithful and essentially surjective on
represented objects over each X. In particular it retains all the
automorphisms of each such object.

A bundle can lack a global representative. The [local presentation
argument](probe-limits.md) gives a cover of X over which a G-bundle
on H X is regular after thickening the cover. This step uses preservation
of local surjections by R on the smooth open site. In the other
direction, H preserves local surjections because in this sheaf
category they are epimorphisms and H is a left adjoint.

There is a further question of effectiveness. For a cover f : Y → X
compare descent for the presheaf of categories F(H –) along f with
descent for F along H f. The restriction functor keeps the local
object and tests the transitions on thickened maps. Here is how to
recover a transition on arbitrary r,s : Z → H Y with common composite
q : Z → H X.

1. Drop both infinitesimal coordinates from r and s and use the
   transition over Z in the first descent problem. This gives a map
   over H Z.
2. Restrict along the graph Z → H Z of the two coordinates of q.
   The endpoints are exactly r and s, since H f retains both coordinates.
3. Graph naturality gives compatibility with restriction. Pullback
   preserves the identity and composition equations, and the same
   construction recovers the compatibility square for morphisms.

The two round trips are `Graph.round` and `Graph.back`.
`Graph.transfer` proves effectiveness for any category-valued functor
on the opposite sheaf category when the original descent functor
along H f is an equivalence. Apply ordinary bundle descent and the
singleton basis for the cover topology on sheaves. This proves that
X ↦ Principal(G, H X) is a stack.

Both stacks now have the same fully faithful, locally generating
input, the represented objects of RG. The forward functor extends
evaluation followed by the regular bundle functor. The inverse
extends the regular bundle functor of RG along that same evaluation
comparison. Restrict both composites to regular objects. Full
faithfulness on modifications lifts the resulting isomorphisms to
`recoverThin` and `recoverThick`. The category equivalence uses
these two isomorphisms via Mathlib's equivalence constructor.

## Transport and its limits

For B from G to K we transport by evaluating, tensoring with B on the
thick base, and applying the inverse comparison for K. The counit
removes the intervening inverse and evaluation in `tensorComparison`.
Naturality covers bundle maps, and `tensor_transformation` supplies
the square for a bibundle map. For a change of parameter,
`parameterComparison` combines the two restriction comparisons with
base change of the actual balanced product.

For the identity bibundle, apply the inverse to the right unitor
and then the inverse unit of the category equivalence. For a
biprincipal B, `cancellation` first removes the intervening comparison
by the counit, then uses the tensor associator, the evaluation of B
against its opposite and the same right unitor. At an input V pulled
back along evaluation of x : Y → R X, `fromPairs` below compares this
operation with the [balanced product on input bundles](prolong-tensor.md)
by the counit at V restricted to H Y and `evaluatedTensor`. Thus the
original anchor and left and right action calculations apply on that
side. This constructs transport by conjugation. A separate small model
of its representing bibundle with total space R of the total space
of B would need its own comparison.

[Checked examples](../../Examples/ProlongGroupoid.lean) recover the
nonsplit clutching bundle and all its endomorphisms, cancel the
change of atlas on that bundle, retain the ineffective rotation and
rule out a global evaluated pair over the diagonal. For the additive
smooth scalar group, composition of automorphisms is addition and
two applications of the Kock–Lawvere isomorphism give four independent
scalar maps on X.

The result concerns ordinary stacks of principal sheaf groupoid
bundles. It assumes neither an atlas by manifolds nor a choice of
global lifts. It supplies no comparison of geometric realizations,
higher stacks or arbitrary sites.
