# Classifying where two Plücker sections give frames

On the six-chart [integral quadric](ordinary-plucker.md), let Q mean that
section j gives a frame. Let P mean that both j and k give frames. The
implication P → Q is an inclusion of opens. The
[checked comparison](../../Examples/PluckerEntailment.lean) constructs two
geometric lifts and an isomorphism between them. One classifies this pair
on the quadric and then changes source to chart j. The other classifies
the preimages directly on chart j.

| Base | P | Q |
|---|---|---|
| Quadric | D₊(xⱼ) ∩ D₊(xₖ) | D₊(xⱼ) |
| Integral chart j | D(xₖ/xⱼ) | Whole chart |
| Extended band overlap jk | Whole overlap | Whole overlap |

The table describes subterminals on the smooth Nisnevich sites of these
schemes. For instance, `transported_premise` says that on **any** smooth
finitely presented test in chart j, the transported P holds exactly when
the coefficient of the kth global section in the j frame has invertible
germ at every point. The proof uses the actual section produced by
[unit-cocycle descent](../../Applications/Geometry/PluckerOrdinaryLine.lean).
The second step uses the pullback of the chart inclusions, whose maps
are obtained by applying the universal ring to the original band maps.

A coordinate can be a frame on one test and fail on another. The two
factors of the [split example](../../Examples/PluckerOrdinary.lean)
recover complementary idempotents by evaluating these sections. The
sections generate together, while none of the six can serve as a single
frame on the whole quadric. This says nothing about an arbitrary linear
combination giving a frame.

The implication is strict. On the identity test of chart 12, section 12
gives a frame. The first factor of the split family detects a point
outside D(x₁₃/x₁₂). Thus `irreversible` rules out even a homomorphism
from Q to P after this base change. The identity is the smooth test.
The point over ℤ/4 only witnesses that the open is proper.

## Why the comparisons compose

1. [Excision and restriction](../../Applications/Geometry/Nisnevich/Restriction.lean)
   give a direct image from sheaves on T to sheaves on S for b ∶ T → S
   with S quasi-compact and quasi-separated. It evaluates on pullbacks of
   tests. When both bases are quasi-compact and quasi-separated and b is
   smooth and finitely presented, postcomposition on tests gives the
   [left exact inverse image](smooth-inverse-image.md) from S to T.
   The six affine charts give compactness and separatedness of Proj
   supplies quasi-separatedness. The first overlap projection is an open
   immersion by the pullback calculation.
2. [Predicate transport](../../SquareKit/SheafPredicateTransport.lean)
   takes the range of the transported inclusion. The comparison with
   local images uses the sheaf image, so witnesses may live on different
   members of a cover. The [quadratic example](../../Examples/NisnevichInverseImage.lean)
   tests this distinction. For an open, `transport_overOpen` computes the
   preimage on the same test.
3. [OpenEntailment.pulled](../../Applications/Geometry/Nisnevich/OpenEntailment.lean)
   identifies the transported carrier with this range and normalizes the
   terminal object. Applying this twice gives an isomorphism of actual
   nested pairs. The [classifier](entailment-classifier.md) retains all
   transformations. Its source comparison and the unit and counit of the
   equivalence lift the isomorphism of pairs to `compare`.
4. `identity` and `successive` insert the site inverse-image comparisons
   on both carriers. The resulting maps agree because a map between
   subterminals is unique. `twice` gives the iterated comparison of lifts,
   keeping both base substitutions visible. The example checks the
   identity, chart and overlap substitutions.

For schemes in universe u the site has objects in u+1 and arrows in u.
The classifier accepts sections in u+1. The predicate proofs work at
these levels directly. The [regular syntax theorem](regular-transport.md)
uses small sites, so applying that syntax verbatim would still require
a suitable presentation or more general presheaf semantics. The closed
point of the affine line breaks equalizer preservation for the Kan
construction. Even a geometric inverse image can fail to preserve
negation, as domain evaluation on arrows demonstrates.

## Decisions for adjacent programmes

- [Crisp reasoning, #1421](https://github.com/VladimirMarko/conaled/issues/1421).
  Reuse the continuous adjunction and regular transport once both
  continuity hypotheses hold. They supply no crisp modality, countable
  product comparison or higher constant-sheaf interpretation.
- [Finite Weil models, #887](https://github.com/VladimirMarko/conaled/issues/887).
  Reuse the open and local-witness tests as tests of an interpretation.
  Mixed Weil maps, the formal covers and higher descent still need their
  own site. In particular [#1332](https://github.com/VladimirMarko/conaled/issues/1332)
  needs a cover comparison for prolonged smooth presentations.
- [Effective descent, #666](https://github.com/VladimirMarko/conaled/issues/666).
  The second client for unit-cocycle descent is the ordinary structure
  sheaf viewed through the right adjoint from rings to bands. Its
  compatible families inherit modules and linear frames. This solves
  the rank-one gluing problem. Quotients with stabilizers still require
  descent of objects and isomorphisms with stack coherence.
- [Coefficient changes, #733](https://github.com/VladimirMarko/conaled/issues/733).
  Reuse universal rings, localization and the signed integral chart
  presentations. [#738](https://github.com/VladimirMarko/conaled/issues/738)
  retains general base extension, other ranks and comparison of line
  functors with all maps.
- [Logical transport, #1409](https://github.com/VladimirMarko/conaled/issues/1409)
  retains the syntax universe question. [#647](https://github.com/VladimirMarko/conaled/issues/647)
  owns broader representability questions. [#555](https://github.com/VladimirMarko/conaled/issues/555)
  retains the limits of change of base. Ordinary sheaf excision supplies
  neither homotopy descent nor motivic localization.
