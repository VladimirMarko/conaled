# Étale principal realization and native comparison

The construction gives a manifold representing every principal sheaf bundle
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
and equivalence of native and sheaf left principality. Actual balanced quotients
have the quotient topology and a derived smooth atlas. Native tensor maps,
unitors, associators, pentagon and triangle agree with the sheaf tensor and its
stack maps. Actual smooth cover spans form a bicategory with full mapping-category
equivalences to bibundles and stack maps. Biprincipal bibundles transport Bourbaki
properness within this selected étale class. Global C4 clutching, BC4 isotropy,
S3 composition, independent-dimensional empty cases and nonreduced tensor
parameters are checked consumers.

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
The commuting-action and full-map comparison below extends these right-principal
results to intrinsic geometric bibundles.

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
equations range across carrier types. This comparison fixes the groupoid and base.
The bibundle comparison and tensor constructions below retain that full-map contract.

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
[SmoothDoubledOrigin](../../SquareKit/SmoothDoubledOrigin.lean). These initial controls did not
identify its represented sheaf with `SmoothClutching.base`.
[SmoothClutchingRealization](../../SquareKit/SmoothClutchingRealization.lean) now
proves that identification from the actual open charts and punctured overlap,
including both inverse and chart equations. The global native consumer below
uses it to transfer the C4 torsor and its no-section obstruction.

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
equations instantiated at the same noncommuting arrows. The tensor consumers
now distinguish those orders through the actual balanced quotient, tensor maps,
chosen coherence maps and anafunctor whiskering.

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

## Geometric tensor, anafunctors and stack maps

For native `P : G → H` and `Q : H → K`, the raw composable-pair manifold is
`{(e,f) // P.anchor e = Q.projection f}`. Its smooth structure is the proved
étale pullback model, with independent source and target dimensions.
[SmoothNativeBibundleTensorQuotient](../../SquareKit/SmoothNativeBibundleTensorQuotient.lean)
proves that the actual balancing relation is exactly the kernel of the smooth
surjective map to the recovered sheaf tensor. That map is open and a local
diffeomorphism. Consequently `quotientHomeomorph` identifies the literal quotient
topology with the recovered carrier. The quotient projection supplies local
sheets; `quotientDiffeomorph` compares the resulting atlas with the recovered
manifold. No quotient representation or inverse is supplied as input.

The canonical native tensor uses that recovered carrier. Its comparison with the
literal balanced quotient, both outer actions and every induced map is explicit.
The smooth universal property in
[SmoothNativeBibundleTensorDescent](../../SquareKit/SmoothNativeBibundleTensorDescent.lean)
factors every smooth balancing-invariant map uniquely, with arbitrary smooth
manifold codomain. Unit and associator representative equations connect the
chosen native maps to actual pairs and triples. Their full naturality, pentagon
and triangle are equalities of structured maps, proved in the `TensorNaturality`,
`TensorPentagon` and `TensorUnits` modules. `TensorInvertibility` characterizes
left principality by an actual smooth two-sided tensor inverse and by equivalence
of the associated stack map.

A native anafunctor is a surjective étale object cover and a smooth functor out of
its actual pullback groupoid. Pullback arrows, common and triple refinements,
cover realization, smooth natural transformations and descent are constructed
from the primitive maps. The mapping category uses transformations on common
covers; composition descends through the triple cover. All maps are retained.
Cover descent requires the stated surjectivity; an empty nonsurjective refinement
is not used to infer global faithfulness.

[SmoothNativeAnafunctorObjectComparison](../../SquareKit/SmoothNativeAnafunctorObjectComparison.lean)
recovers a span from a bibundle using its actual total-space cover. The tautological
regular-bundle trivialization is natural on all objects and arrows. Cover tensor
comparison and cancellation derive object recovery, natural unit and counit,
triangles, and full mapping equivalences. The composition module constructs the
actual smooth pullback span and compares it with the balanced tensor. The
`Presentation` record in
[SmoothNativeAnafunctorBicategory](../../SquareKit/SmoothNativeAnafunctorBicategory.lean)
contains only manifold/groupoid/geometry data. Its actual span identity and
composition are the bicategory operations; horizontal maps and coherence are
derived using the full-faithful comparison and chosen unit/compositor maps.

The stack comparison uses the actual tensor action on arbitrary principal bundles
at every sheaf parameter. `SheafGroupoidPrincipalBibundle` identifies principal
bundles with bibundles from the discrete represented groupoid on their base,
including all maps and parameter change. The stack tensor coherence module
identifies the chosen compositor and unit components before transferring
associativity and unit laws. `SheafGroupoidBibundlePseudofunctor` packages the
proved choices as Mathlib pseudofunctors. Native `Presentation.toBibundle` and
`Presentation.toStack` use those choices, and the full hom equivalence has the
actual mapping functor as its forward functor.

## Properness and global controls

Here properness means Mathlib's Bourbaki `IsProperMap` for the full
`arrow ↦ (source arrow, target arrow)` map. It includes the isotropy arrows.
[TopologicalProperBaseChange](../../SquareKit/TopologicalProperBaseChange.lean)
proves proper base change without separation assumptions and reflection along a
quotient map. `SmoothNativeGroupoidProperness` identifies the actual pullback
arrow manifold with the topological source-target pullback. It gives preservation
along any étale object map and reflection along a surjective étale cover.
[SmoothNativeBibundleProperness](../../SquareKit/SmoothNativeBibundleProperness.lean)
constructs the division diffeomorphism between the two anchor-cover arrow
manifolds, preserving endpoints, and proves properness equivalence for a
biprincipal native bibundle. Both anchor-cover hypotheses come from principality.
These statements do not claim that étaleness is invariant under arbitrary Morita
presentations. The existing finite-action properness theorem still requires a
Hausdorff object manifold; the new cover and bibundle transport theorems do not.

[The global consumers](../../Examples/SmoothNativeBibundleGlobal.lean) connect the
following constructions rather than testing only isolated fibers:

- `NativeClutching` uses the derived doubled-origin base isomorphism and existing
  all-stage torsor reconstruction to obtain an actual global C4 total manifold.
  Its primitive right action uses inverse arrow labels. Local sheets prove native
  principality. The original no-section theorem excludes every continuous global
  section, since a continuous section of the étale projection is smooth.
- The actual tensors through `C4 → C4 × C4 → C4` have a projection-preserving
  diffeomorphism back to that original total. It is built from the native
  associator, the actual diagonal/projection comparison and the unitor. The two
  tensors therefore retain the global no-section obstruction. The chosen triple
  associator also acts on the globally glued sheaf bundle, and the actual
  total-space anafunctor/composite comparisons are instantiated.
- `Ineffective` uses native zero-dimensional BC4 and trivial-group presentations.
  The collapse induces an equivalence of chart orbit classes at every sheaf
  parameter but identifies the quarter-turn and identity loops. Its recovered
  native bibundle has no tensor inverse, left principality or stack equivalence.
  The orbit statement does not concern all global torsor classes.
- `Nonreduced` sends the dual-number value `1 + ε` through the actual balanced
  quotient map. The projection still reads `1 + ε`, with `ε ≠ 0` and `ε² = 0`.
  Restriction along arbitrary stage endomorphisms is proved; doubling and then
  killing ε give the stated different observations.
- `NonHausdorff` pulls the proper S3 action groupoid back along an actual
  doubled-origin smooth cover. The resulting groupoid is proper and its object
  manifold is not Hausdorff.

[The tensor consumers](../../Examples/SmoothNativeBibundleTensor.lean) additionally
retain noncommuting S3 quotient actions and transformations, chosen pentagon and
triangle, nonidentity translation covers, full-map naturality, cubing as the
bare-surjectivity counterexample, nonsurjective anchors, and empty covers with
independent model dimensions. The original native controls remain imported.

## Requirement and boundary map

| Contract | Checked construction |
|---|---|
| Primitive native actions and all maps | `SmoothNativeBibundle`, realization/recovery/maps/principality; retained structured unit, counit and triangles. |
| Actual balanced topology and smooth closure | `SmoothNativeBibundleTensor`, `TensorQuotient`, `TensorDescent`; kernel, quotient homeomorphism, derived atlas and smooth universal property. |
| Tensor operations and coherence | `TensorMaps`, `TensorActions`, `TensorCoherence`, `TensorUnits`, `TensorPentagon`, `TensorNaturality`; representative equations and full map laws. |
| Invertibility | `TensorInvertibility`; primitive left principality iff smooth tensor inverse iff stack-map equivalence. |
| Native functors and refinements | `SmoothNativeFunctor`, `SmoothNativeNaturalTransformation`, groupoid pullback/realization and anafunctor refinement/descent modules. |
| Full anafunctor comparison | `SmoothNativeAnafunctorMapping`, comparison/coherence/object comparison/composition/bicategory modules; actual common-cover maps, global recovery and chosen bicategorical operations. |
| Stack tensor and functor-induced recovery | `SheafGroupoidBibundleFunctorCoherence`, refinement coherence, principal-bibundle bridge, stack tensor maps/coherence and pseudofunctor modules. |
| Qualified properness | Topological base-change/reflection and native groupoid/biprincipal division comparisons, retaining full source-target arrows. |
| Global and separating consumers | Native tensor/global example modules, native action comparison and derived clutching base realization; C4, BC4, S3, nonreduced, non-Hausdorff, empty and cubing controls above. |

The selected class remains Type-sized, finite-dimensional, boundaryless real
étale groupoids and their right-principal bibundles on the original smooth
presentation site. Arbitrary sheaf parameters and all biequivariant maps are
included. The independent model dimensions, empty cases and arbitrary smooth
right anchors remain part of the contract.

Broader geometric existence is an explicit boundary checklist: general
Lie/submersion groupoids need their own quotient and smooth-descent closure;
boundaries/corners and other sites need corresponding realization and cover
results; larger universes need separate size management. None follows merely
from the selected étale theorem or an orbit-class calculation.

Focused builds check the new Lean claims and connected consumers. Exact-candidate
integrated validation, axiom audit and independent Standards/Spec review are
coordinated separately; the implementation report does not replace those checks.
