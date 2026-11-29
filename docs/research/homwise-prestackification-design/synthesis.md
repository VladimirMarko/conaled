# Homwise prestackification: design decision

Issue [#731](https://github.com/VladimirMarko/conaled/issues/731) requires an
object-preserving correction of arbitrary native groupoid-valued
pseudofunctors, including the full categories of strong transformations and
modifications.

## Independent assessment

Three independently assigned lenses examined the same problem and constraints:
contract/foundations, implementation/use, and alternatives/generality. Their
initial reports and checked experiment receipts were frozen before synthesis.
The originating orchestrator authorized implementation after reading all three.

The conclusions depend on different evidence:

- **Contract.** The checked experiment identified the native terminal hom
  equivalence, its identity/composition equations, the monoidal sheafification
  unit, and the natural map on inverse arrows. This justified using enrichment
  internally. It did not establish the assembled pseudofunctor, inverse laws or
  universal property.
- **Use.** The experiment constructed the slice hom map of an arbitrary native
  strong transformation and its unique extension into a prestack hom sheaf.
  Terminal evaluation recovered the actual component map, including identity
  constraints. This supplied the start of extension, not its functoriality or
  the extension of every modification.
- **Alternatives.** The experiment proved the base-change comparison by local
  bijectivity. This removed the initial probe's right-Kan-extension requirement
  and supported a hom universe independent of the site universes, conditional
  on the required sheafification/locality instances. Uniqueness compared this
  map with the Kan-based map where both exist.

Agreement among the assessments was not treated as a proof. The final native
assembly and universal-property proofs discharge the obligations that the
experiments left open.

## Adopted construction

For objects `M,N` over `X`, sheafify Mathlib's native `F.presheafHom M N`
on `J.over X`. Evaluate at `id_X` for corrected arrows. Keep the original
objects through mutually inverse `ofObj` and `toObj`.

Use finite-product-preserving sheafification to transport the hom enrichment.
Expose the resulting identities, composition, inverse and unit equations in
native category language. The object wrapper is nominal: this prevents Lean
from selecting the original category instance when a corrected one is intended.
The `IsGroupoid` instance belongs to the actual corrected `Category`.

For restriction, use the local-bijective base-change comparison followed by
Mathlib's native `overMapCompPresheafHomIso`. The checked implementation proves
the identity/composition comparisons for arbitrary corrected arrows, then
assembles the native pseudofunctor and strong unit.

An early milestone was the isomorphism with the **assembled** native
`presheafHom`, compatible with that unit. Prestackness and local bijectivity
are derived from this isomorphism.

## Proof boundary

The unit need not be surjective on global arrows or injective on fibers.
Equality on terminal unit images therefore cannot determine a map on all
corrected arrows. The implementation first proves equality of maps of
presheaves, using local surjectivity and target separatedness, and only then
evaluates at the terminal object.

This rule is used for:

- inverse laws and restriction coherence;
- extension preserving composition and restriction;
- naturality of lifted modifications on every corrected arrow.

The universal property uses actual `Bicategory.precomp` as its forward functor.
The older stackification universal theorem assumes fully faithful input fibers
and stack targets, so it is unsuitable here. Its native transformation calculus
and the library's equivalence-square calculus are reused.

## Positive consumer

The retained external-presentation consumer is a weak action of
`Multiplicative (ZMod 2)` on the one-object groupoid of
`Perm (Fin 3) × Multiplicative (ZMod 2)`.

All restriction functors are identities. The normalized central compositor is
`c(a,b) = (1, ofAdd (a*b))`; its cocycle equation is proved in Lean. Its value at
the two nonidentity base arrows is nonidentity. The example checks that the
actual unit retains this compositor, noncommuting arrows, and a nonidentity
central modification, including recovery through actual precomposition.

This consumer is supplied directly as a native pseudofunctor. It does not enter
through a chosen internal object/arrow-sheaf presentation. A chosen-pullback
family pseudofunctor was another credible consumer proposed in assessment; the
weak action tests the required coherence and modification boundary with less
additional family infrastructure.

## Retained scope

The implementation also recovers both actual #729 units, including subsequent
represented completion. Empty-cover identifications and new joint-cover arrows
are checked on the original opens site. Separate empty-cover and joint-cover
object counterexamples show why effective object descent remains necessary.

See [the construction report](../homwise-prestackification.md) for public
interfaces, assumptions, checked applications and the validation boundary.
