# Ordinary charts inside formal presentations

The [external argument](../history/myers/bridge.md#recovering-the-classical-stack)
uses a category of finite-Weil products and higher sheaves. The calculations
below isolate two parts that work before that model is available. They use
ordinary Lean mathematics, including classical choice.

## Which way does reduction go?

[FormalOpen](../../SquareKit/FormalOpen.lean) uses the existing
[Euclidean domains](../../SquareKit/SmoothOpenEmbedding.lean) and
[finite smooth presentations](../../SquareKit/SmoothPresentationCategory.lean).
For a principal open U with smooth function algebra B, give a presentation A,
an augmentation p from A to B and a section s from B to A. Require
a − s(p(a)) to be nilpotent for every a. This amounts to a nil kernel
and needs no common exponent. These data and the hom types live in Type.
The formal charts form the induced category on the opposite presentations,
so an arrow X → Y is **any** smooth homomorphism from Aᵧ to Aₓ.

An ordinary chart kills nilpotents. Transport a nilpotent along the
localization comparison and evaluate at every point to see this, also
for an empty open. Thus a map from an ordinary chart to X factors
uniquely through the geometric inclusion of its reduction. The inclusion
i of ordinary charts is fully faithful and left adjoint to reduction.
For an algebra map f from Aᵧ to Aₓ the reduced pullback is pₓ ∘ f ∘ sᵧ.
The counit at X is represented by pₓ. The split section need not be
preserved. The [two maps out of the dual line](../../Examples/FormalOpen.lean)
with coordinates x and x + ε agree along the counit and differ on
the infinitesimal stage. Naturality of the chosen projections would
identify them.

The dual chart uses the existing presented dual algebra, scalar inclusion,
zero evaluation and nilpotent difference lemma. Principal overlaps of
ordinary opens remain pullbacks even when tested by formal points, by
reflection from the presentation category. This supplies an overlap
calculation. It leaves open the coverage and descent comparison for
the full family of Weil thickenings.

## What is recovered before descent?

For simplicial presheaves, restriction r along i has left adjoint E
by the [existing pointwise Kan construction](../../SquareKit/SimplicialPresheafKan.lean).
The stage adjunction gives its right adjoint R by precomposition with
reduction. The [two fully faithful functors](../../SquareKit/FormalOpenKan.lean)
use the invertible unit of E ⊣ r and counit of r ⊣ R. The first
uses full faithfulness of i and pointwise colimits. The second evaluates
the inverse comparison of ordinary charts inside the given presheaf.
The coefficient universe is independent. The representable calculation
uses the Kan comparison and the inverse unit. These are isomorphisms
and hom-set comparisons in ordinary functor categories.

For #887 and #888 we still need to realize the finite-Taylor algebras
for the selected Weil family, compare their morphisms and coverings,
and justify passage through higher descent. The [#802 site](myers-smooth-model.md)
uses arbitrary principal covers on finite presentations. Its objects can
be more general than split thickenings. Neither restriction of that topology
nor agreement with the finite-Weil topology follows from the adjunction.
In particular this work gives no derived mapping-space comparison, higher
universe interpretation, or preservation of the realized quotient nerve.

## Local finite labels

For #889, [BranchLabels](../../Applications/Orbifolds/BranchLabels.lean)
uses Mathlib's compact-preimage criterion with the continuity of both
étale maps. A Hausdorff compactly coherent endpoint product suffices.
The [proper-anchor theorem](../../Applications/Orbifolds/ProperLocalBranches.lean)
then supplies neighborhoods, bisections and a finite index given by actual
arrows over the center pair. For any pair in the neighborhoods, a label
occurs if the source belongs to its domain and the branch takes it to
the target. The source determines its argument uniquely. This converts
the previous sum over branches to a subtype of labels. Shrinking the
windows preserves the label of each surviving arrow by disjointness.

The [tests](../../Examples/BranchLabels.lean) use disk bisections, a
unit diagram with unequal endpoints and distinct labels acting identically.
A label predicate can have empty support. This calculation on ordinary
fibers does not choose a single label for a generalized section.
[Sheaf branches](../../SquareKit/SmoothBranchRealization.lean) allow local
choices. Identifying these with quotient paths and deriving the four
Weil lifting comparisons over formal stages are still required.
