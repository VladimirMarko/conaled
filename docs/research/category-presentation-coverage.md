# Which categorical presentations can share proofs?

The December 12, 2026 [#708](https://github.com/VladimirMarko/conaled/issues/708)
survey found the same double and triple overlaps in three descent proofs.
All eight objects and maps in each case reduce to the ones in
[SplitSheaf.Cech](../../SquareKit/SplitSheafCech.lean). That is the clearest
next reuse check. The broader family adapters have different payoffs. A
display-base fibration would open a Mathlib interface directly, while restricting
the span action would lose data that its current callers exercise.

This supplements the [original coverage table](category-presentations.md#coverage-and-adoption-table).
Read both tables together. The original links, November 24 nLab readings,
alternatives, laws and historical searches stand at their recorded revisions.
Below, the additional nLab articles were read via their live HTML on December
12, 2026. They supply the mathematical alternatives. The source of evidence
for availability and use is project `ba677efc210fe746ba2ff6464f5aa50c209bc64b`
and [Mathlib `56a00585`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory)
under Lean 4.35.0. Checked clients below are existing declarations in that
tree. The final overlap comparison is a separate elaboration probe.

## Reproduce the sample

Run at the project pin. Count an importer once per module. Follow named local
imports transitively, stopping at external modules. Exclude `SquareApplications`
itself from the consumer table. An indirect importer has no direct edge to
the target. Neither the local graph nor token matches count theorem applications.
The latter include comments, miss aliases and omit inferred instances. As in
the original survey, the script recognizes the local single-line import format.

```sh
direnv exec . python3 - <<'PY'
from pathlib import Path
from collections import Counter
import re
files = list(Path('.').glob('*.lean'))
for root in ('SquareKit','Applications','Examples'):
    files.extend(Path(root).rglob('*.lean'))
source = {'.'.join(p.with_suffix('').parts): p.read_text() for p in files}
imports = {k: set(re.findall(r'^import (\S+)', s, re.M)) for k,s in source.items()}
def closure(module):
    seen, queue = set(), list(imports[module])
    while queue:
        x = queue.pop()
        if x not in seen:
            seen.add(x)
            queue.extend(imports.get(x, []))
    return seen
modules = (closure('SquareApplications') & source.keys()) | {'SquareApplications'}
direct = Counter(x for k in modules for x in imports[k]
                 if x.startswith('Mathlib.CategoryTheory.'))
print(len(modules),len(direct),direct.total())
print(sorted(direct.items(), key=lambda p: (-p[1],p[0]))[:10])
targets = ['Mathlib.CategoryTheory.'+x for x in
           ('SingleObj','Whiskering','Equivalence','Functor.KanExtension.Adjunction')]
targets += ['SquareKit.'+x for x in (
    'RawTransformation','CategoryQuotient','CommaUniversal','CommaLawful','FiniteDependentCorrespondence',
    'CoGrothendieckMap','Internal.CoherentFamilyFibration','Internal.CoherentSheafFibration',
    'Family','TypeFamily','Internal.PathTransport.DisplayCategory','SplitSheaf','SplitSheafCech','SpanAction',
    'SheafGroupoid','SheafGroupoidCompletion','SimplicialPresheaf','SimplicialPresheafKan')]
consumers = modules - {'SquareApplications'}
paths = {k:closure(k) for k in consumers}
for t in targets:
    d = {k for k in consumers if t in imports[k]}
    indirect = {k for k in consumers if t in paths[k]} - d
    print(t,len(d),len(indirect),len([k for k in indirect if k.startswith('Examples.')]))
for token in (r'KanExtension|\.lan\b',r'\bend_\.',r'\b(?:coend|HasCoend|cowedge|dinatural)\w*'):
    print(token,sorted(k for k in modules if re.search(token,source[k],re.I)))
PY
```

The closure has 5,111 local modules with 521 direct edges to 184 distinct
`Mathlib.CategoryTheory` modules. After `SingleObj`, the most frequent direct
import is `Bicategory.Functor.LocallyDiscrete` (14). Both
`Limits.Shapes.Pullback.IsPullback.Basic` and `Limits.Types.Pullbacks` tie
`Whiskering` (12). The indirect counts change that ordering even in this sample.

| Target under Mathlib.CategoryTheory or SquareKit | Direct | Indirect | Of those indirect, Examples |
|---|---:|---:|---:|
| SingleObj | 18 | 256 | 189 |
| Whiskering | 12 | 1,175 | 368 |
| Equivalence | 10 | 401 | 107 |
| Functor.KanExtension.Adjunction | 1 | 6 | 4 |
| RawTransformation | 2 | 7 | 5 |
| CategoryQuotient | 2 | 0 | 0 |
| CommaUniversal | 1 | 1 | 1 |
| CommaLawful | 3 | 2 | 1 |
| FiniteDependentCorrespondence | 1 | 0 | 0 |
| CoGrothendieckMap | 2 | 11 | 5 |
| Internal.CoherentFamilyFibration | 1 | 0 | 0 |
| Internal.CoherentSheafFibration | 2 | 1 | 1 |
| Family | 8 | 639 | 152 |
| TypeFamily | 4 | 33 | 32 |
| Internal.PathTransport.DisplayCategory | 1 | 2 | 2 |
| SplitSheaf | 10 | 515 | 116 |
| SplitSheafCech | 4 | 220 | 55 |
| SpanAction | 2 | 6 | 5 |
| SheafGroupoid | 4 | 146 | 27 |
| SheafGroupoidCompletion | 3 | 11 | 9 |
| SimplicialPresheaf | 3 | 7 | 5 |
| SimplicialPresheafKan | 1 | 5 | 4 |

For example, [CommaUniversal](../../Examples/CommaUniversal.lean) gets
the cone API via `CommaPullback` and uses `tagCone` and `reset`.
[MotivicKan](../../Examples/MotivicKan.lean) uses the
[geometric specialization](../../Applications/Geometry/MotivicKan.lean)
of ordinary extension. The local `KanExtension` or `.lan` search finds just
`SimplicialPresheafKan` and its `Coherence` companion. The `end_.` search
finds only `SimplicialPresheaf`. The coend, cowedge and dinaturality scan
prints an empty list. These are useful reasons to include both left Kan
extensions and ends. They provide little evidence for prioritizing a coend
adapter. In particular the [#686 witness sums](witness-convolution.md) use
finite ordered decompositions, retaining multiplicity over arbitrary semirings.
Reassociation of sums supplies neither a universal cowedge nor a coherent
categorical realization.

**Included** are all original rows, the four family candidates below, ordinary
simplicial presheaf extensions and mapping objects, local codes, descent,
groupoid presentations, corrections and completions, and selected dependent
and cubical witnesses. **Deferred** are a coend/Day convolution comparison,
derived extension, higher localization and hyperdescent, an arbitrary internal
category translator, one-object and fibration biequivalences, unrestricted
higher coherence and an exhaustive declaration census. These require their own
maps, hypotheses or clients. No inference about the absence of mathematics
follows from a missing module name.

## Ordinary interfaces and existing callers

These checks retain the adoption decisions in the
[#712 ledger](reconstructible-presentations-search.md#remaining-adoption-decisions-27-november-2026).
Unless specified, an ordinary category on `Type u` has hom level `v`, with
independent pairs for different categories. The original table and linked
source descriptions give the mathematical alternatives for these rows.

| Interface and scope | Reuse, recovery and checked observations |
|---|---|
| Raw categories, maps and transformations, independent levels | [Linear.Maps](../../Applications/Linear/Maps.lean) already derives `matrixDecode` by left whiskering `coordinateDecode` and its naturality proof, over `R : Type` with `CommSemiring R`. `interpretation_commutes` specializes that equation to every input vector. Keep [tagged transformations](../../Examples/RawTransformations.lean) as the semantic-relation control. No second proof to replace in the ledger’s other raw callers. |
| Quotients, one-object categories, equivalences | [LawfulQuotient.equivalence](../../SquareKit/CategoryQuotient.lean) needs a congruence on an ordinary category. [CategoryCharacterizations](../../Examples/CategoryCharacterizations.lean) uses `SingleObj.mapHom` (monoids may have different levels), `erased`, `retained` and `mapped_composite`. Only classes recover. No duplicate comparison found. A raw syntax quotient would need representative-level laws first to use this bridge directly. |
| Comma and arrow categories | `SquareKit.Comma.Universal.equivalence` and `precomposeNat` retain compatible transformations over independently sized category inputs. `arrowPullbackIsLimit` uses common Cat levels. `Comma.Exact` works over one Type level. Keep the [matrix square](../../Examples/MatrixCompilerPreservation.lean) over raw operations. There is one square proof and no repeated lawful factorization. Preserve its nonidentity shuffle. |
| Limits, pullbacks and adjunctions | `CategoryCharacterizations.Representability.selected_pair` recovers (4,6) at 3 via the represented binary fan in Type. `Adjunctions` tests unit, counit and postcomposition. [Mixed base change](../../Examples/MatesBaseChange.lean) already reuses both projection and pasting proofs in the geometric specialization. Invertibility needs pullback preservation. A general `AdjointComparison` has four independent level pairs and does not discharge this premise. |
| Closed structure and Yoneda | [#740](affine-polynomial-compilation.md) recovers tuples from actual over-base scheme arrows via `geometricEquiv` for a commutative ring. [#739](geometric-ambient-compiler.md) uses matching levels in its concrete presheaf category, including internal exponentials for the sum-free language. [`unique_geometric_recovery`](../../Examples/GeometricAmbientCompiler.lean) needs representable endpoints. Keep `ClosedMap` for raw comparisons. Replacing internal exponentials with arbitrary stagewise functions would change the claim. |
| Monoidal categories and monads | Mathlib `MonoidalSingleObj.endMonoidalStarFunctorEquivalence` recovers the endomorphism presentation with coherence. `Monad.monadMonEquiv` transports operations and morphisms for one category. `CategoryCharacterizations.Monads.multiplication_recovered` checks `programLiftMonad` on `Assembly.{u}`. No second ordinary monoid construction identified. |
| [Lawvere theories](https://ncatlab.org/nlab/show/Lawvere+theory) and [matroids](https://ncatlab.org/nlab/show/matroid) | [#617 delivered](lawvere-finitary-monads.md) `FinitaryMonad.canonicalEquivalence` between operations and native finitary monads on `Type u` preserving filtered colimits of size `u,u`, including substitution-preserving maps and monad morphisms. Keep the nonskeletal quotient by generator-respecting natural isomorphism distinct from equality of representatives. [Finite geometric lattices](geometric-matroids.md) use `Geometric.matroid` for atomistic upper-modular complete lattices and recover flats up to order isomorphism. [#630](https://github.com/VladimirMarko/conaled/issues/630) still owns functorial recovery on isomorphisms. General matroid morphisms would be a further choice. |

## Presheaves and changes of index

* **Evaluation and ends are available.** Compare [presheaves](https://ncatlab.org/nlab/show/presheaf)
  with their representable probes and [ends](https://ncatlab.org/nlab/show/coend)
  with universal wedges. `SheafifiedYoneda.evaluation` uses equal site object,
  hom and Type levels and needs subcanonicity only for `subcanonicalIso`.
  For `C : Type a` of hom level `b`, [SimplicialPresheaf](../../SquareKit/SimplicialPresheaf.lean)
  uses `Cᵒᵖ ⥤ SSet.{max a b v}`. `mapping` via flipped simplicial objects
  and `direct` via Mathlib’s [`enrichedHom`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/FunctorCategory.lean)
  agree by `comparison` and `comparison_comp`. `yonedaIso`, `evaluate_pre`
  and `evaluate_post` retain the simplicial operations and both variances.
  [`positiveDegreeEnd`](../../Examples/SimplicialPresheaf.lean) exercises more
  than a set of vertices. No duplicate end construction found.
* **Ordinary [Kan extension](https://ncatlab.org/nlab/show/Kan+extension)
  is available.** For `L : C ⥤ D` with both categories at `a,b` and the
  preceding values, [`Kan.adjunction` and `pointwiseIso`](../../SquareKit/SimplicialPresheafKan.lean)
  compare the universal map out of `L.op.lan` with colimits over
  `CostructuredArrow L.op Y`. The left functor sends C-presheaves to
  D-presheaves. Restriction goes back. [`compIso`, `idIso` and `indexMap`](../../SquareKit/SimplicialPresheafKanCoherence.lean)
  retain composition, units and changes of index functor. Use this existing
  API for the [smooth-site client](motivic-kan-extension.md) at `a=u+1, b=u`.
  [`transportedDouble_not_representable`](../../Examples/SimplicialPresheafKan.lean)
  additionally assumes `[HasInitial D]` to rule out representability of the
  transported coproduct of two copies of a representable. The extension
  itself needs no initial object. No derived inverse image follows.
* **Elements and totals are available for selected systems.**
  Mathlib’s discrete-fiber `grothendieckTypeToCat` and strict
  `GrothendieckEquivalence.extendEquivalence` do not express arbitrary
  pseudofunctor modifications. For `F,G : LocallyDiscrete Sᵒᵖ ⥤ᵖ Cat.{b,a}`,
  [`CoGrothendieckMap.homFunctor`](../../SquareKit/CoGrothendieckMap.lean)
  maps strong transformations and modifications. A total map over `σ` uses
  a vertical arrow into the reindexed target. The [#705 bridge](coherent-family-fibration.md)
  compares coherent diagrams on arrows of the category of elements with
  direct families on elements, keeping every natural transformation. For
  context levels `max v (u+1) (w+1)` and target `a,b`, total object and hom
  levels are `max (u+1) v (w+1) a b` and `max u v w b`. The
  [clients](../../Examples/CoherentFamilyFibration.lean) distinguish the two
  substitution orders and retain a noninvertible collapse. Removing the
  specified restriction isomorphisms defeats recovery. The unit and counit
  project trivially and both directions preserve cartesian arrows. This
  supplies neither chosen-cleavage equality nor the general converse.
* **Local sheaf codes also have changing-context recovery.** For a fully
  faithful `G : B ⥤ D` with independent category levels, #725 assumes cover
  density of `CostructuredArrow.toOver G Γ` for each slice and the stated
  structured-arrow limits in `Type w`. [`CoherentSheafOver.totalEquivalence`](../../SquareKit/Internal/CoherentSheafFibration.lean)
  uses heterogeneous totals to preserve `w`, rooted locality, arbitrary fiber
  maps and cartesian transport. No subcanonicity required. [#726](coherent-sheaf-diagrams.md)
  uses `diagramEquivalence` and `cartesianDiagramEquivalence` over fixed context
  diagrams, keeping noninvertible vertical transformations. The
  [equalizer application](../../Examples/CoherentSheafDiagrams.lean)
  transports supplied limiting forks. It proves no new existence theorem.
  [#723](indexed-descent-coherence.md) already shares fixed-source inverse
  squares and the cartesian-lift proof. Neither overlap refinements nor
  effective gluing are repeated instances of those proofs.

## Descent, groupoids and higher data

Use [sheafification](https://ncatlab.org/nlab/show/sheafification),
[descent](https://ncatlab.org/nlab/show/descent),
[stack](https://ncatlab.org/nlab/show/stack) and
[groupoid object](https://ncatlab.org/nlab/show/groupoid+object) to distinguish
reflection of sections, gluing of arrows, and effective descent of objects.
Write `C : Type u`, `Category.{v} C`, `J` a Grothendieck topology and
`m = max u v`. For the represented rows use sheaves valued in `Type m` and
fiber categories with objects at `max (u+1) (v+1)` and homs at `m`. The
base for these rows is the category of sheaves with locally surjective
singleton covers. The original-site rows instead keep `J` on `C`.

| Available construction | Maps, compatibility and recovery boundary |
|---|---|
| [#678/#679 action presentation](action-stackification-morita.md) | A labelled action chart and a torsor with equivariant map have different objects. Under the specified local generation and stack hypotheses, precomposition gives an equivalence on strong transformations and modifications. [`chartModificationEquiv`](../../Examples/ActionStackification.lean) recovers modifications between two maps into a stack. [`ineffective_quotient_retains`](../../Examples/ActionMorita.lean) distinguishes the quarter turn from the identity after quotienting. The chart itself can fail effective descent. |
| [#719/#720 change of coordinates](../../SquareKit/SheafGroupoidChartPresentation.lean) | For `SheafGroupoid.Operations` with laws and fixed atlas, two endpoint pullback presentations give `Chart.changeEquivalence` on each parameter, `changeTransformation`, substitution, identity and composition comparisons. Recover actual arrows via [`Chart.arrowEquiv`](../../SquareKit/SheafGroupoidChart.lean). Changing coordinates keeps the object atlas. |
| [Change of atlas](groupoid-branches.md) and [#728](../../SquareKit/SheafGroupoidAtlasInvariance.lean) | A commuting `r : U ⟶ V` with `r ≫ q = p` gives `atlasMap` and `atlasTransformation` with identity/composition comparisons. Full faithfulness alone need not cover objects. Local surjectivity of `r` or the source atlas `p` gives the corresponding completed equivalence and mapping comparison. [Disk common refinement](../../Examples/GroupoidAtlasComparison.lean) retains both projections and unit comparisons. |
| [#727 principal bundles](general-groupoid-completion.md) | No global action presentation needed. Objects over `X` have an anchor, action, unique connecting arrows and a locally surjective total projection. Equivariant maps descend. `Bundle.universalEquivalence` uses actual precomposition by the regular-bundle unit. `Bundle.completeMap` acts with invertible modifications and unit/composition comparisons. [`no_global_chart` and `ineffective_retained`](../../Examples/GeneralGroupoidCompletion.lean) separate local generation from a global trivialization and from forgetting isotropy. The action clients recover under their original assumptions. |
| [#722 bibundles](etale-principal-realization.md) | The represented calculus also has balanced tensor and a [bibundle bicategory](../../SquareKit/SheafGroupoidBibundleBicategory.lean). The native smooth comparison requires realization and the selected étale hypotheses. It retains anchored biequivariant maps, tensor associativity and units. This is a distinct change of presentation from reindexing one family. |
| [#729 constant group arrows](arrow-sheafification.md) | For `X : TopCat.{0}` and a group in `Type 0`, `constantIso_unit` and `normalizedIso_unit` compare actual sheafification units. Raw constant labels can disagree on the empty open. Normalization fixes that defect but still cannot glue distinct labels on disjoint points. [Both non-sheaf controls](../../Examples/ArrowSheafification.lean) recover locally constant arrows with nontrivial loops after correction. [#730](https://github.com/VladimirMarko/conaled/issues/730) owns finite-limit transport of a whole internal presheaf groupoid, including its objects and unit. |
| [#731 homwise correction](homwise-prestackification.md) | `HomwisePrestackification.prestackify` keeps the objects of a pseudofunctor into `Cat.{r,w}`, sheafifying slice homs using `HasSheafify` and `WEqualsLocallyBijective` at `r` on every slice. `universalEquivalence` recovers whole mapping categories into prestacks via the actual unit. Object descent is a separate step. |
| [#732 original-site completion](original-site-stackification.md) | For prestacks use covering sieves and arrows over intersections. `presentationIsStack` proves effectiveness. Starting with uncorrected input, `originalUniversalEquivalence` uses the composite unit into `Cat.{max u v r, max u v r w}` under #731’s slice assumptions. Its hom maps are locally bijective. Pointwise full faithfulness belongs to the second step. [Joint and empty families](../../Examples/SheafGroupoidOriginalSite.lean) matter. `SheafGroupoid.OriginalSite.completionEquivalence` compares the restricted represented system along `sectionParameter`, with `comparisonUnit`. The mapping equivalence for that unit uses proved descent and local generation. Section representation alone gives no equivalence of sites or general transfer of mapping categories. |

For higher cells, compare [bicategories](https://ncatlab.org/nlab/show/bicategory)
with [cubical sets](https://ncatlab.org/nlab/show/cubical+set). Use the
following selected interfaces under their own hypotheses.

* [#703](../../SquareKit/FiniteDependentCorrespondence.lean) compares a fixed
  small dependent hom with coordinates in `ZMod 2 × ZMod 4` via
  `dependentCellEquiv`. `reassociate` relates the two comma presentations.
  [`selectedOne` and `selectedThree`](../../Examples/FiniteDependentCorrespondence.lean)
  separate actual cells with common boundaries. Keep the whiskering and
  endpoint transports. Ordinary quotient equality cannot recover this data.
* [#700](native-structure-sethood.md) proves `wholePathsIsSet` using target
  carrier sethood in both cubical models. [#701](native-finite-coherence.md)
  supplies selected associators, triangle and pentagon comparisons for
  pointed endomorphisms, with lawful filling and actual witnesses. For
  `Description.{u}` the code contexts use `u+1`. Comparing constructed cells
  by a 3-path cannot produce a missing boundary. [#702](restricted-decoder-prerequisites.md)
  delivered the integer line comparison and inspected the restricted universal
  decoder. The subsequent [face obstruction](restricted-universe-filling-obstruction.md)
  proves that exact decoder admits no lawful Cartesian filling.
* [Original](../../SquareKit/Internal/Cubical/SmallFamilyDecoding.lean)
  and [Cartesian](../../SquareKit/Internal/Cubical/CartesianSmallFamilyDecoding.lean)
  `underlyingFamily` transformations now share decoder laws (#821).
  `universalDecode_eq` recovers each functor into `Type u`. Keep the two
  selected fillings separate. [#822](https://github.com/VladimirMarko/conaled/issues/822)
  supplies native preservation composition across the description grammar.
  Neither comparison discharges higher descent. [#721](https://github.com/VladimirMarko/conaled/issues/721)
  still owns that question beyond ordinary stacks.

## Rank the remaining family comparisons

[Displayed categories](https://ncatlab.org/nlab/show/displayed+category)
organize objects and arrows over a base. [Fibrations](https://ncatlab.org/nlab/show/Grothendieck+fibration)
add cartesian lifts. A [span](https://ncatlab.org/nlab/show/span) also varies the
other leg. Ranking here weighs added capability and reusable proof against
caller data and ongoing maintenance. It ranks investigations, with no
commitment to implement new interfaces.

1. **Structural display maps, missing adapter.** For `M : StructuralModel.{u}`,
   [`displayBase`](../../SquareKit/Internal/PathTransport/DisplayCategory.lean)
   already projects all commuting squares to context substitutions.
   `comprehensionFullyFaithful` recovers squares and `display_cartesian`
   gives the unique factor over every composite. First consider specializing
   Mathlib `Functor.IsStronglyCartesian` and `Functor.IsFibered` for this
   projection, keeping `displayReindex` as the selected lift. The benefit is
   access to generic factorization without any new caller choices. The cost
   is reconciling indexed equalities with Mathlib’s `IsHomLift` API. Keep
   [`representation` and `representedSectionsOver`](../../SquareKit/Internal/PathTransport/Representability.lean)
   for term recovery. The representability module directly imports the display API and does not
   repeat a general factorization proof. No demand to reconstruct types
   from arbitrary arrows or to preserve selected fillers follows.
2. **Chosen pullbacks and Type families, missing packaging.**
   For `C : Type u`, hom level `v` and pullbacks, take all commuting
   slice maps. Reindex `Over Γ` contravariantly by `Over.pullback σ`.
   Compare Mathlib [`pullbackId` and `pullbackComp`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Over/Pullback.lean)
   with [`Family.identityIso` and `compositionIso`](../../SquareKit/Family.lean)
   on both projections. [`composition_natural`, `associativity` and unit laws](../../SquareKit/FamilyCoherence.lean)
   already compare maps and transport terms. For `Γ : Type u` and
   `A : Γ → Type u`, [`TypeFamily.pullbackIso`](../../SquareKit/TypeFamily.lean)
   compares the split Sigma display, and `terms` and `term_substitution`
   recover sections. Packaging a pseudofunctor with a total comparison to
   the arrow category could expose arbitrary changing-base squares. The
   maintenance cost is repeated alignment with the chosen comparisons.
   [Finite and sheaf examples](../../Examples/FamilyCoherence.lean)
   compare two successor substitutions on the finite family and three
   substitutions in the sheaf example. No recoding needed there.
3. **Split sheaves, available fibers and a possible total comparison.**
   [`restriction`, `categoryFunctor`, `pseudofunctor` and `overEquivalence`](../../SquareKit/SplitSheafCategory.lean)
   already give strict contravariant reindexing and recovery in `Over X`
   including every family map, for sheaves valued in independent `Type w`.
   [`displayTerms` and `display_term_substitution`](../../SquareKit/SplitSheafCoherence.lean)
   recover sections. Aligning `displayReindex` with chosen pullbacks could
   lift the equivalences over all base arrows using the preceding comparison.
   This requires coherent unit and composition squares and vertical recovery.
   Merely taking a total is already available through CoGrothendieck.
   [Joint descent](../../SquareKit/SheafDisplayFamilyDescent.lean) at `w=m`
   instead needs effective coproducts and singleton gluing. That client
   does not duplicate a total comparison.
4. **Restricted span action, defer.** For the same `C` and pullbacks,
   [`SpanAction.pseudofunctor`](../../SquareKit/SpanAction.lean) targets
   `Cat.{v,max u v}`. The span `Γ ←σ Δ →id Δ` acts by pullback then
   identity pushforward. A coherent restriction would compare this action
   with `Over.pullback σ`, preserving units and composite comparisons via
   `unitIso` and `compositionIso_eq_beckChevalley`. It could use the second
   adapter but would add span-compositor bookkeeping and retain only this
   part of the action. [`collapse` and `native_twice_recovery`](../../Examples/SpanAction.lean)
   and [successive interpretations](../../Examples/SpanInterpretationComposition.lean)
   require payloads, arbitrary apex maps or pullback preservation. There is
   no inverse reconstruction of those supplied operations from restriction
   in this comparison.

The first two would expose additional capabilities without a demonstrated
second proof in these clients. Revisit under #289 and #647 for a consumer of
generic cartesian factorization or changing-base square recovery. The
following smaller opportunity already has three clients.

## A specific adoption check for #235 and #666

[SplitSheafStack](../../SquareKit/SplitSheafStack.lean),
[SheafTorsorStackDescent](../../SquareKit/SheafTorsorStackDescent.lean) and
[SheafGroupoidBundleStackDescent](../../SquareKit/SheafGroupoidBundleStackDescent.lean)
each construct a display’s double and triple overlaps. In all three,
`transport_identity` specializes `D.hom_self` along the diagonal and
`transport_cocycle` specializes `D.hom_comp` along the same three pair maps.
The geometry already exists in `SplitSheaf.Cech` and has another
[consumer in smooth quotient comparisons](../../SquareKit/SmoothQuotientCechGeneratedOverlap.lean).
The bundle descent implementation arrived with #727 (commit `0af1f2ea`),
after the #723 comparison. This repetition occurs within singleton descent,
independently of #723’s distinction between descent and changing-context totals.

The following scratch check passed at the survey pin using existing local
build outputs. It checks the actual maps, including the two pair expressions
written using `pair` in the callers and `lift` in the provider. It neither
builds a refactored caller nor audits a new library declaration.

```sh
probe=$(mktemp --suffix=.lean)
cat > "$probe" <<'LEAN'
import SquareKit.SplitSheafStack
import SquareKit.SheafTorsorStackDescent
import SquareKit.SheafGroupoidBundleStackDescent
import SquareKit.SplitSheafCech
open SquareKit CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {X : Sheaf J (Type (max u v))} (A : SplitSheaf.Ty X)
LEAN
for client in SplitSheafStack SheafTorsor.Stack SheafGroupoid.Bundle.Stack; do
    for names in overlap:double first:first second:second diagonal:diagonal \
                 triple:triple pair12:firstSecond pair13:firstThird pair23:secondThird; do
        echo "example : $client.${names%:*} A = SplitSheaf.Cech.${names#*:} A := rfl" >> "$probe"
    done
done
direnv exec . lake env lean "$probe"
```

The next concrete check is to reuse those maps under all three public
interfaces and test whether the transition equations can be shared **before**
evaluating them on elements. Keep restriction contravariant and compose
transition 12 then 23 to obtain 13. Compare the actual categorical arrows,
including the identity over the diagonal. The cover assumption enters
effectiveness, not these overlap definitions. Preserve the public reductions
without adding assumptions. A more general proof that forces transports back
onto each caller may cost more than the current short local arguments.

Retain each client’s own evaluation. [Sheaf displays](../../Examples/SheafDisplayDescent.lean)
include noninvertible collapse and failed faithfulness without coverage.
[Torsors](../../Examples/TorsorStack.lean) require equivariance, distinct loops
and gluing without a global trivialization. [Groupoid bundles](../../Examples/GeneralGroupoidCompletion.lean)
also retain the anchor, actual connecting arrows and ineffective isotropy.
These are acceptance examples for any future implementation. No new general
descent interface, global migration or productivity claim is selected here.
