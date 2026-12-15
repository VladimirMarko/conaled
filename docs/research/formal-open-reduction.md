# Ordinary charts inside formal presentations

The [external argument](../history/myers/bridge.md#recovering-the-classical-stack)
uses a category of finite-Weil products and higher sheaves. The calculations
below isolate parts that work before that model is available. They use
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

## Lifting through a chosen branch

On a split nil chart X, a function is invertible exactly when its
reduction is. To lift a unit, first apply the section. Its difference
from the original is nilpotent, so adding that difference back preserves
invertibility. This argument uses no naturality of the section.

A map from X to an ordinary domain U factors through the principal
subdomain where g is nonzero if its reduction does. Indeed, the
reduced factorization makes the pullback of g a unit after reduction.
The unit test above and the [localization property](../../SquareKit/SmoothOpenSubdomain.lean)
give a unique lift. Uniqueness on the reduced domain recovers the
specified factorization, even for an empty domain.

Now suppose a map p from U to V restricts to an isomorphism from
one principal open to another. Given a map X → V and a lift of its
reduction into this source branch, first lift into the target open.
Apply the inverse branch and include into U. Any competitor with the
same reduction also lands in the chosen branch by the first result.
There the isomorphism forces equality. [FormalOpenLift](../../SquareKit/FormalOpenLift.lean)
proves this uniqueness and compatibility with every formal change of
test chart, including substitutions mixing parameters and nilpotents.

Run `lake build Examples.FormalOpenLift`. The [examples](../../Examples/FormalOpenLift.lean)
add ε to the coordinate on any principal subdomain of the line.
The resulting map has the original reduction and differs from the
undisplaced map whenever the subdomain has a point. The entire
displaced map lifts through a specified inverse branch.

This proves a local statement with a supplied branch. Passing from an
étale atlas to such branches, gluing lifts over a cover, and comparing
paths in a quotient still require geometric and descent arguments.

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

The [Weil tensor comparison](weil-tensor.md) realizes finite Weil
thickenings of principal Euclidean opens. Base change along the
projection carries ordinary principal covers to covers on the
[#802 site](myers-smooth-model.md), which uses arbitrary principal
covers on finite presentations. Its objects can be more general than
split thickenings. For #887 and #888 the full comparison of morphisms
and topologies with the finite-Weil site, the corresponding sheaf
comparison and higher descent remain open.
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

## Weil probes over a point

[WeilPresentation](../../SquareKit/WeilPresentation.lean) turns a
finite-dimensional commutative real algebra A with real augmentation
and nilpotent augmentation ideal into a formal chart over the point.
It uses the [existing Taylor interpretation](../../SquareKit/SmoothNilpotent.lean).
A useful strengthening is that **every** real algebra map from A into
a smooth algebra is smooth. The target need not be augmented. Apply
Taylor uniqueness to the image ideal, which inherits the source bound.
This compares evaluation after the map with evaluation on the images
of the generators.

Take a surjection from a finite polynomial algebra to A and a finite
list generating its kernel. Impose exactly that list on the free smooth
algebra, interpreting polynomials in the coordinate functions.
Evaluation descends to the smooth quotient. Conversely, the ordinary
algebra map back from A exists by the polynomial kernel condition.
It is smooth by the preceding argument. The two composites are identities
by polynomial surjectivity and freeness on smooth generators, respectively.

The presentation can be supplied explicitly. For existence, finite
dimension and Noetherianity of ℝ give finite presentation. The choice
of a particular presentation is classical. `Coordinates.arrows` converts
every real algebra map into a chart arrow in the opposite direction and
recovers the original map. Identity and composition are checked.
`Coordinates.points_pull` computes the action on points of the line.
In particular different choices can be compared using the identity
algebra map in both directions. [WeilProbes](../../Examples/WeilProbes.lean)
exercises the nonzero class of y⁶ from the [rank-15 algebra](weil-fifteen.md).
These probes over a point supply the right factor of the
[smooth coproduct over a principal Euclidean open](weil-tensor.md).

## The obstruction on actual chart arrows

[FormalTangents](../../Applications/Orbifolds/FormalTangents.lean)
takes D(V) to be the presented stage with algebra ℝ ⊕ V and square-zero
ideal V. A linear map V → W induces D(W) → D(V). Write D for D(ℝ)
and D₂ for D(ℝ × ℝ). The algebra of D₂ is the pullback of the two
augmentations from dual numbers to ℝ. The two nilpotents multiply to
zero, unlike iterated dual numbers. The actual restriction of a line
coordinate to the closed point reads its scalar part. Consequently
any two tuples of D-points with equal restrictions glue uniquely on
D₂, even for a countable product. `glue_axes` checks this on chart
arrows. The [algebraic base change](tensor-pullback.md) of the square
is also checked. This last fact alone gives no assertion about
internal mapping objects or higher descent.

Fix a chart X, a point o and a family of maps pᵢ from X to the line.
The test `Lifts` asks for a map from D(V) into X that restricts to o
and gives the prescribed zero-based tuple under all pᵢ.
For an infinite index type, `no_based_lifts` refutes the conjunction of

- a unique lift for every tuple on D, and
- existence of a lift for every tuple on D₂.

Indeed, a compatible family of lifts is forced in the directions used
by the [linear obstruction](orbifold-coordinates.md). Restrict any
chosen D₂ lift to an axis or the diagonal. Uniqueness on D identifies
the result. Scaling works the same way. Record the nilpotent coefficient
of every presentation generator. Two D lifts with identical coefficients
agree on generators, since restriction along the zero linear map fixes
their scalar parts by the same uniqueness. Thus the original tuple is
recoverable. This would inject the infinite tangent product linearly
into a finite coordinate space. The argument applies even to a singular
finitely presented chart. On the ordinary line at zero the tests have
unique lifts in every finite direction.

For #890 the remaining step is to deduce these based lifts from an
actual finite-dimensional étale atlas after lifting zero to a point and
passing to an open chart. One must also prove the internal reduced
predicate for the product and prove the converse with geometric atlas
data. The represented test does not assume or prove that quotient
paths have already been interpreted in this category.
