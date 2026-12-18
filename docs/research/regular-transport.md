# Which way does a formula travel?

For a geometric morphism from sheaves on D to sheaves on C, use the
**inverse image** H from C-sheaves to D-sheaves. Start with
[`Regular.model`](../../SquareKit/Internal/RegularContexts.lean).
Give the old presheaf model, sheaf proofs for its carriers, H and sheaf
proofs for its relations. The terms use unary operations. Binary relation
symbols denote closed subfunctors of the indicated product.

[`formula_compare`](../../SquareKit/Internal/RegularTransport.lean) says
that the image of the old predicate equals the new predicate pulled back
along the context isomorphism. Use `formula_image` to compute on the new
context and `valid` to transport a semantic inclusion. A source derivation
can first pass through [soundness](../../SquareKit/Internal/SheafSoundness.lean).
`formula_identity`, `context_comp` and `formula_comp` check the comparisons
under identity and successive changes.

## What a second interpretation can reuse

| Operation | Sufficient structure used here |
|---|---|
| Carriers, unary operations and the map to the new environment | A functor. The components are the images of the variable projections. |
| Invertible context comparison, terms and substitution | Preservation of finite products. The comparison for a relation uses the two-variable environment. |
| Closed image of a predicate inclusion | Preservation of monomorphisms. The pointwise range of the mapped mono presents a sheaf. |
| Atomic substitution and conjunction | Preservation of pullbacks. |
| Equality | Preservation of the indicated equalizer. |
| Local image | An adjunction with H on the left and preservation of monomorphisms by H. |

For a closed predicate P, `localImage_inclusion` gives the local image of
true along the composite of the subtype inclusion with the map. On this
composite, [`SheafImage.imageEquiv`](../../SquareKit/SheafImage.lean)
identifies sections with Mathlib’s sheaf image, naturally over the target.

The [predicate proofs](../../SquareKit/SheafPredicateTransport.lean)
allow independent universes for objects, arrows and sections on each side.
For local existence, test inclusion into each closed predicate Q. Factorization
through Q transposes across the adjunction. The right adjoint preserves monos,
so its image of Q is again a closed predicate. Apply the local-image universal
property on the original site and transpose back. The existential step then
uses Beck–Chevalley for the square of projections with horizontal context
isomorphisms.

The syntax uses small sites, possibly of different sizes. Sorts and symbols
are in universe u. Sections are in max u w and max u w′ respectively.
The smooth site of a scheme in universe v has objects in v+1 and arrows
in v. Use the predicate proofs directly there. Applying the syntax would
also require a suitable site presentation or a generalization of the
presheaf semantics.

For a scheme map T → S, [restriction](../../Applications/Geometry/Nisnevich/Restriction.lean)
along base change sends sheaves on T to sheaves on S. To move formulas
from S to T one needs a left exact left adjoint. An
[adjunction between continuous site functors](../../SquareKit/Internal/ContinuousAdjunction.lean)
supplies one by precomposition with the left adjoint on sites. Continuity
of the base change functor alone establishes only the restriction here.

## Two tests

In the [diamond](../../Examples/RegularTransport.lean), local witnesses
over U and V restrict to distinct booleans on W. No witness exists over
X. Precomposition with the constant site functor at W now gives a witness
even over X. Reflection of pointwise existence would fail.

In the arrow category of sets the generic proposition is the empty set
mapping to a singleton. Its negation is the empty arrow. Indeed, any point
of the codomain of a test arrow gives a common generalized element with
the generic proposition. Domain evaluation sends both arrows to the empty
set, although the negation of the empty set in sets is true. A compiler
using the regular result must keep negation, higher-order operations and
reflection of validity outside its guarantee.
