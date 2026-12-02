# Global realization of principal bundles for étale groupoids

This milestone constructs a manifold representing every principal sheaf bundle
over a realized manifold when the groupoid object and arrow sheaves are realized
and its target is a local diffeomorphism. The construction uses the original
smooth presentation site, including its nonreduced stages. It does not ask for a
representative of the bundle total space.

This is part of #722. Geometric tensor products, the full anafunctor comparison,
properness transport, and the global C4 clutching application remain unfinished.

## Mathematical contract

Let `H` be `SheafGroupoid.Operations SmoothOpenSite.topology` with its laws.
Let `objects : object n O ≅ H.objects` and `arrows : object n A ≅ H.arrows`,
where `O` and `A` are real smooth manifolds modeled on `Space n`. Let
`target : A → O` be a local diffeomorphism whose realization is `H.target`.
For any real smooth manifold `M` modeled on `Space m` and any
`P : Bundle.Principal H (object m M)`,
[realizationIso](../../SquareKit/SmoothGroupoidBundleRealization.lean) constructs

```text
object m (Total objects arrows target ht ht_eq P) ≅ Bundle.total P.
```

The two dimensions are independent. Neither the manifolds nor their total spaces
require Hausdorffness, second countability, compactness, or a chosen point.
All types and covering families here are Type-sized. The model is real,
finite-dimensional, and boundaryless. A non-étale target, corners, and arbitrary
universe enlargement are outside this theorem's contract.

[BundleGeometry](../../SquareKit/SmoothGroupoidBundleGeometry.lean) constructs a
surjective local diffeomorphism from this total manifold to `M`, a smooth anchor
to `O`, and a smooth action on the actual anchor–target pullback. Each map comes
with an equality of realized sheaf morphisms.
[BundleActionLaws](../../SquareKit/SmoothGroupoidBundleActionLaws.lean) proves the
unit and associativity equations using smooth insertion maps. Its iterated action
domain is a second actual anchor–target pullback; its insertion maps realize the
original groupoid composition and successive action. These equations hold at all
presentation stages before smooth maps are reconstructed.

## Construction and proof boundaries

1. [BundleAtlas](../../SquareKit/SmoothGroupoidBundleAtlas.lean) refines a manifold
   chart cover by local lifts from the given principal bundle. The existing
   principal-bundle local isomorphism identifies each restriction with a regular
   bundle. No globally constant fiber is chosen.
2. [RegularPullback](../../SquareKit/SheafGroupoidRegularPullback.lean) identifies
   a regular bundle total with the pullback of the groupoid target. The normalized
   [étale model](../../SquareKit/SmoothEtalePullbackModel.lean) uses the actual
   subtype pullback with an atlas of dimension `m`. It is smoothly isomorphic to
   the existing transverse pullback atlas and inherits its all-stage comparison.
3. [DescentGluing](../../SquareKit/SmoothEtaleDescentGluing.lean) reconstructs smooth
   transition maps from represented pullback squares. Its varying local models
   are glued with Mathlib `TopCat.GlueData`. Transition inverse and cocycle laws
   use injective real labels only after the sheaf equations are established.
4. [GluingRealization](../../SquareKit/SmoothEtaleGluingRealization.lean) descends
   the local maps through an ordinary open cover. Its chart inclusion and
   projection equations are equations of sheaf morphisms.
5. [GluingComparison](../../SquareKit/SmoothEtaleGluingComparison.lean) proves the
   inverse comparison by descent along a locally surjective coproduct of local
   models. Equal sections at an arbitrary stage factor through the represented
   overlap. Thus the inverse laws concern every stage, rather than just real
   points. This generic theorem accepts arbitrary cartesian local models of a
   sheaf. `BundleRealization` derives those models from `P` itself.
6. The represented groupoid unit proves target surjectivity. Local target
   pullbacks and the covering chart family then prove surjectivity of the global
   projection. Smooth action laws follow by full faithfulness from the original
   bundle action, using the generic
   [action-total calculus](../../SquareKit/SheafGroupoidBundleActionTotal.lean).

Continuity is retained in `smooth_of_etale_comp`: smoothness after an étale
projection alone cannot select a continuous sheet. The geometric principality
contract still needs a smooth division map and its inverse equations. Pointwise
freeness and transitivity alone will not discharge that remaining obligation.

## Checked uses and statement assessment

[The regular-bundle consumer](../../Examples/SmoothEtaleBundleRealization.lean)
uses a trivial action of an arbitrary discrete group on `Space 1` and pulls it
back along the constant map from `Space 2`. The global construction is compared
by a diffeomorphism with the independently constructed regular pullback. Distinct
group labels give distinct points in its total space; the C4 quarter turn and
identity are explicitly distinguished. This checks different base/groupoid
dimensions, a nonsurjective anchor, and retained ineffective isotropy through the
new global realization theorem.

[The gluing consumer](../../Examples/SmoothEtaleGluing.lean) checks an empty gluing
and the smooth doubled-origin manifold. The latter is proved non-Hausdorff in
[SmoothDoubledOrigin](../../SquareKit/SmoothDoubledOrigin.lean). These controls do
not yet identify its represented sheaf with `SmoothClutching.base` or transfer
the nontrivial C4 clutching torsor's no-section theorem. That application remains
required by #722.

The universal theorem permits arbitrary principal bundles; the regular example
does not restrict that quantifier. Conversely, these examples do not establish
balanced quotient topology, geometric principality, or anafunctor coherence.
The already delivered sheaf bibundle calculus and original-site completion are
reused as dependencies, not counted as new geometric results.

## Sources and library inventory

Meyer and Zhu develop principal bundles, anafunctors, and their bicategorical
comparison in [Groupoids in categories with pretopology, sections 3.6, 6.2 and
7.3](https://arxiv.org/html/1408.5220v2). Their smooth-manifold instance in section
9.3 assumes Hausdorff spaces. Their treatment of étale topological covers in
section 9.2.8 is a useful comparison, but does not supply this non-Hausdorff smooth
realization theorem. The construction above proves its local smoothness and
all-stage descent within the repository. We use the arXiv version for these
section references, without transferring theorem numbers from the published
[TAC version](https://www.tac.mta.ca/tac/volumes/30/55/30-55abs.html).

At pinned Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`,
`Mathlib.Topology.Gluing` supplies the actual gluing colimit, open chart embeddings,
and their overlap laws. `Mathlib.Geometry.Manifold.Instances.Quotient` supplies a
charted-space quotient for a free properly discontinuous group action; its TODO
explicitly leaves the smooth-manifold theorem open. It does not supply the
varying groupoid principal-bundle realization used here. The present proof reuses
`ProjectionSheets`, existing transverse realization, manifold full faithfulness,
open-chart descent, and sheaf effective-epimorphism descent from this repository.

## Remaining parent obligations

All following work remains assigned under #722. This milestone does not close
that issue or claim an equivalence of the full geometric mapping categories.

| Obligation | Required next result |
|---|---|
| Geometric principality | Smooth division map on the actual equal-base fiber product; inverse equations and smooth-cover contract. |
| Bibundle closure | Realize both commuting actions and all biequivariant maps, preserving their anchors. |
| Balanced tensor | Construct the ordinary balanced quotient topology and prove its smooth realization and agreement with the sheaf tensor. |
| Anafunctors | Cover spans, all maps on common refinements, vertical composition via triple-refinement descent, actual composites/units, compositors and bicategorical coherence. |
| Properness | Prove transport with explicit separation and cover hypotheses for the geometric anchor map; no unrestricted Morita étaleness claim. |
| Global consumers | Actual nontrivial C4 clutching total over its global non-Hausdorff base and no section; BC4 ineffective map; S3 composition order; refinement and nonreduced controls. |
| Broader geometric classes | General Lie/submersion and other site choices require separate closure results beyond the selected étale theorem. |

Focused builds check the changed Lean claims and consumers. Immutable-candidate
validation, axiom audit, and independent Standards/Spec review are recorded by the
coordinating implementation workflow; this source report does not assert that a
review has already passed.
