# Étale principal realization and native comparison

This milestone constructs a manifold representing every principal sheaf bundle
over a realized manifold when the groupoid object and arrow sheaves are realized
and its target is a local diffeomorphism. The construction uses the original
smooth presentation site, including its nonreduced stages. It does not ask for a
representative of the bundle total space.

The native interface now compares intrinsic smooth right-principal bundles with
all principal sheaf bundles for a fixed native étale groupoid and realized base.
It includes every smooth anchored equivariant map, recovery in both directions,
natural structured unit and counit, and both triangle identities.

The comparison now extends to native bibundles: both commuting actions, every
smooth biequivariant map, structured natural unit and counit, both triangles,
and equivalence of native and sheaf left principality. This is a fixed-pair
object-and-map comparison. Geometric tensor products, their coherence, the
anafunctor comparison, properness transport, and the global C4 clutching
application remain assigned under #722.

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
projection alone cannot select a continuous sheet. The smooth division construction below supplies geometric principality for each
reconstructed principal bundle. Its proof uses the all-stage cartesian square;
pointwise freeness and transitivity alone are not the hypothesis used.

## Smooth geometric principality

[SheafGroupoidBundleDivision](../../SquareKit/SheafGroupoidBundleDivision.lean)
proves that the original action-total map and its first projection form the
pullback of the bundle projection with itself. It derives this square from the
existing `Bundle.localIso` and the reindexing pullback, so no division map is
supplied as input. The argument applies to arbitrary sheaf test objects.

[SmoothGroupoidBundlePrincipality](../../SquareKit/SmoothGroupoidBundlePrincipality.lean)
constructs `EqualBase` as the actual subtype of pairs of native total-space points
with equal base projection. Its smooth structure comes from the étale pullback
model and its all-stage square `model_isPullback`. Comparing that square with the
action square gives `actionPairing`, a diffeomorphism. `actionPairing_apply`
identifies its coordinates as `(action q, q.val.1)`. Thus smooth invertibility is
proved for the actual action pairing, rather than assumed for an unrelated map.

The inverse's arrow component is `division`. It is smooth from the equal-base
manifold to the native arrow manifold. `divisionLift_first`, `division_target`
and `division_spec` identify its initial point, target, and action result.
`division_action` recovers the original arrow after action pairing, and
`division_unique` proves uniqueness for any arrow with those endpoints and action
result. Together with the already proved surjective étale projection, these give
the smooth-cover and smooth-division properties for every reconstructed `P`.
They do not yet define or compare the full intrinsic category of geometric
bibundles with both commuting actions.

The [division consumer](../../Examples/SmoothEtalePrincipality.lean) exercises
these results on the discrete-group regular example over `Space 2`. It recovers
the actual arrow label from an action pair even though the group acts trivially
on the one-dimensional object manifold. Injectivity of the action pairing proves
that different labels act differently on the principal total; a concrete C4
quarter-turn control checks this conclusion. This checks a consequence of smooth
principality through the new diffeomorphism, beyond the earlier distinction of
points obtained from the independent regular model.

## Native operations and geometric principality

[SmoothNativeGroupoid](../../SquareKit/SmoothNativeGroupoid.lean) takes actual
object and arrow carriers, source, target, unit, inverse and composition on the
subtype of composable pairs. Endpoint, unit, inverse and associativity laws are
separate from this operation data. Smoothness is stated on the actual pullback
manifold. A target local diffeomorphism and smooth inversion derive source
étaleness. The interface derives the endpoint-indexed categorical groupoid; it
does not give the total arrow space the sigma topology of its hom sets.

[SmoothNativeGroupoidRealization](../../SquareKit/SmoothNativeGroupoidRealization.lean)
constructs the represented sheaf operations and their laws. Actual pair and
triple manifolds, their smooth maps and their cartesian realization squares give
the factorization equations for arbitrary sheaf parameters. Thus native
operation laws extend to the original site's nonreduced stages.

The native
[Principal interface](../../SquareKit/SmoothNativePrincipalBundle.lean) takes a
smooth right action, its ordinary laws, a surjective étale bundle projection and
unique actual anchored arrows between points over the same base. The anchor may
be nonsurjective, and the base and groupoid dimensions are independent. Neither
a represented total sheaf nor a mapping equivalence is an input field.

[SmoothEtaleMaps.diffeomorphOver](../../SquareKit/SmoothEtaleMaps.lean) proves
that a continuous bijection over étale projections has a smooth inverse. Its
argument combines topological cancellation with smoothness through an étale
projection. The projections need not be surjective, and their dimensions may
differ. Continuity of the map remains an explicit premise. The
[pullback model](../../SquareKit/SmoothEtalePullbackModel.lean) and
[swap comparison](../../SquareKit/SmoothEtalePullbackSymmetry.lean) retain the
actual subtype topology while comparing the required atlases. These results
derive the native action-pairing diffeomorphism and smooth right division from
the unique-arrow condition. The cover requirement is retained separately.
`Principal.ofPairing` accepts an existing geometric proof of the actual pairing;
`ofPairing_recover` proves agreement with the unique-arrow presentation, and
`ofPairing_actionPairing` identifies the reconstructed pairing with the supplied
diffeomorphism.

## Native and split right-principal comparison

[SmoothNativePrincipalRealization](../../SquareKit/SmoothNativePrincipalRealization.lean)
realizes native actions over arbitrary sheaf parameters. The mixed action domain
is an actual iterated étale pullback. Its smooth after-first and composed-arrow
maps establish the generalized action law through pullback uniqueness. The
native pairing diffeomorphism gives the all-stage principal square, and smooth
local inverses of the surjective étale projection establish local surjectivity
on the site. These are the hypotheses used to construct the split principal
bundle.

[SheafGroupoidBundleFromTotal](../../SquareKit/SheafGroupoidBundleFromTotal.lean)
provides the intermediate conversion from generalized actions on a total sheaf
to split families. Its display is the pair of projection and anchor. The native
client proves this adapter's generalized laws; they are not additional fields of
the native input. The adapter evaluates and reflects actions at every site stage
using sheafified representables and naturality. In particular, it does not infer
equality of arbitrary sheaf morphisms from real-point evaluations.

[SmoothNativePrincipalMaps](../../SquareKit/SmoothNativePrincipalMaps.lean)
constructs `homEquiv` between every smooth native equivariant map and every
split-bundle map, proves both inverse laws, and preserves identities and
composition. A split map determines a total sheaf map with both indices retained.
Manifold full faithfulness reconstructs the smooth map. Reflection of the action
on the actual represented action domain establishes native equivariance. Native
maps have derived smooth equivariant inverses by principality and étaleness.

[SmoothNativePrincipalRecovery](../../SquareKit/SmoothNativePrincipalRecovery.lean)
starts with an arbitrary split principal bundle. The earlier varying-model global
realization constructs its native total. Its projection, anchor and action are
then used to build `Recovery.principal`. The actual action-domain arrow
coordinate, unit pair and mixed composition equations identify the reconstructed
operations with their native formulas. Unique anchored arrows follow from the
proved smooth division theorem. This converse does not restrict the bundle to a
regular example or require a supplied representative.

`counitTotalIso` is the original all-stage total realization comparison after the
split-display isomorphism. Its projection and anchor equations give
`counitFamily`; the total-action square proves equivariance at every site stage.
This yields `counitIso`, an isomorphism of the original structured principal
bundles. `recoverMap` transports every split map through that comparison and the
proved full Hom equivalence. Its identity, composition and counit-naturality
laws are proved.

[SmoothNativePrincipalComparison](../../SquareKit/SmoothNativePrincipalComparison.lean)
derives the native unit from the full Hom comparison, including its smooth
inverse. `unit_natural` and `Recovery.counit_natural` state naturality for all
bundle maps. `unit_counit` and `counit_unit` prove the two triangle identities as
equalities of structured maps. The native API is parameterized by its carrier; comparison maps and naturality
equations range across carrier types. This comparison fixes the groupoid and base;
commuting left actions and the full geometric bibundle comparison remain the next
obligation.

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

[Native controls](../../Examples/SmoothNativeGroupoid.lean) check the S3
composition convention with noncommuting permutations. The native right action
uses the inverse of the discrete label, matching composition `comp(g,h) = h*g`.
The represented S3 groupoid satisfies its laws over arbitrary sheaf parameters.
The native bibundle controls below additionally recover its identity bibundle
and check the recovered action on these noncommuting arrows.

The constant-anchor unit bundle has base `Space 2` and object space `Space 1`,
with a proved nonsurjective anchor. A second pair of unit bundles has projections
related by translation by one. `recovered_shiftMap` passes that nonidentity map
through native recovery and both global comparison maps, then recovers the
formula `x - 1`; `recovered_shiftMap_nonidentity` distinguishes it from the
identity at zero. `recoveredEmpty_isEmpty` proves that global recovery creates no
points for the empty native total, with a nonempty object manifold and different
base/groupoid dimensions. This exercises the structured comparison and its naturality,
beyond a separately computed map. The
[étale-map controls](../../Examples/SmoothEtaleMaps.lean) include empty carriers
with independent dimensions and a doubled-origin non-Hausdorff comparison.

The universal theorem permits arbitrary principal bundles; the regular example
does not restrict that quantifier. Conversely, these examples do not establish
balanced quotient topology, full geometric mapping categories, or anafunctor coherence.
The already delivered sheaf bibundle calculus and original-site completion are
reused as dependencies, not counted as new geometric results.

## Native commuting bibundle comparison

[SmoothNativeBibundle](../../SquareKit/SmoothNativeBibundle.lean) adds a smooth
left action on the actual projection–source pullback to a native right-principal
bundle. Its primitive laws preserve both anchors and make the two actions
commute. No represented sheaf, recovered carrier, or comparison is a field of
the native record. Maps are all smooth biequivariant maps; their inverses follow
from right principality. Left principality requires a surjective local
diffeomorphism of the right anchor and unique pointwise left transport. It
provides a derived action-pairing diffeomorphism and smooth division.

[Realization](../../SquareKit/SmoothNativeBibundleRealization.lean) proves the
left unit, composition, and mixed commutation equations using actual smooth
iterated pullbacks. The generalized action equations hold for arbitrary sheaf
test objects. [Maps](../../SquareKit/SmoothNativeBibundleMaps.lean) gives both
map translations, their inverse laws, and identity/composition preservation.
[Recovery](../../SquareKit/SmoothNativeBibundleRecovery.lean) reconstructs the
smooth left action of an arbitrary split sheaf bibundle on the already recovered
right-principal total. `counit_left` proves that the original family comparison
preserves that action at every presentation stage. `counitIso`, `recoverMap`,
`unit`, their naturality equations, and `unit_counit`/`counit_unit` retain the full
biequivariant structure. This establishes essential surjectivity and full
faithfulness at a fixed pair of native étale groupoids, before constructing a
geometric tensor or bicategory.

[Principality](../../SquareKit/SmoothNativeBibundlePrincipality.lean) proves
`leftPrincipal_iff`. Forward, the native action-pairing diffeomorphism realizes
a pullback, yielding unique left transport for arbitrary test sheaves; the
surjective étale anchor yields local surjectivity. Backward, the opposite sheaf
bibundle is globally realized as a right-principal bundle. Its étale projection
transports through a reconstructed cross-dimensional diffeomorphism of totals
to the original right anchor. Real-stage evaluation is used only for the
pointwise uniqueness clause, after the smooth-cover clause is established.
Consequently the proof does not mistake bare set-surjectivity for a smooth cover.

[Connected controls](../../Examples/SmoothNativeBibundle.lean) retain the
nonsurjective anchor from dimension 2 to dimension 1 and carry translation by
one through full biequivariant recovery. The identity and empty bibundles use
`leftPrincipal_iff`; the empty case has different model dimensions and recovery
creates no points. Cubing on the real line is smooth and bijective, with unique
pointwise left arrows. Its equal-anchor pairs are smoothly parametrized by the
diagonal and division in that parameter is smooth. Its derivative at zero is
zero, so it is not a local diffeomorphism: both native and realized sheaf left
principality fail. This separates the smooth-cover clause from pointwise
principality and smooth diagonal division. A dual-number parameter and the
nonidentity epsilon-killing map specialize native action naturality at a
nonreduced stage. The S3 identity sheaf bibundle is recovered as a native
commuting bibundle, with structured counit and both left and right action composition
equations instantiated at the same noncommuting arrows. Full geometric tensor
composition of these examples remains in the parent assignment.

The native comparison inherits the earlier theorem's Type-sized, real,
finite-dimensional boundaryless assumptions. It adds no Hausdorffness,
second-countability, nonemptiness, anchor-surjectivity, or equal-dimension
assumption to right-principal bibundles. Left principality adds exactly the
specified cover and unique-transport conditions. The empty and cubing consumers
check these boundaries independently of the reconstruction formulas.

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
that issue or supply geometric tensor composition and its bicategorical comparison.

| Obligation | Required next result |
|---|---|
| Intrinsic geometric bibundles | Fixed-pair object/all-map comparison and left-principality equivalence are now proved above; retain their assumptions when constructing tensor composition. |
| Bibundle closure | Both actions and all maps are realized; closure of the actual geometric balanced quotient remains. |
| Balanced tensor | Construct the ordinary balanced quotient topology and prove its smooth realization and agreement with the sheaf tensor. |
| Anafunctors | Cover spans, all maps on common refinements, vertical composition via triple-refinement descent, actual composites/units, compositors and bicategorical coherence. |
| Properness | Prove transport with explicit separation and cover hypotheses for the geometric anchor map; no unrestricted Morita étaleness claim. |
| Global consumers | Actual nontrivial C4 clutching total over its global non-Hausdorff base and no section; BC4 ineffective map; S3 geometric tensor application beyond the checked recovered actions; full common/triple-refinement and nonreduced tensor consumers. |
| Broader geometric classes | General Lie/submersion and other site choices require separate closure results beyond the selected étale theorem. |

Focused builds check the changed Lean claims and consumers. Immutable-candidate
validation, axiom audit, and independent Standards/Spec review are recorded by the
coordinating implementation workflow; this source report does not assert that a
review has already passed.
