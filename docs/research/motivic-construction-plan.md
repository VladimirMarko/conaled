# Constructing motivic applicability: dependency plan and first construction

This report delivers the planning contract of [#572](https://github.com/VladimirMarko/conaled/issues/572)
under [#555](https://github.com/VladimirMarko/conaled/issues/555), following the
[reusable six-functor argument](six-functor-reusable-argument.md) and
[exceptional-Hom transport study](exceptional-hom-motivic-transport.md).
It selects a relative affine-line precursor and specifies its construction.
It does not construct SH, choose a complete higher foundation, or close the parent programme.

Source inspection uses conaled `f7712b0fa9fe66813a86db8d94a1fa0791a38227` and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` (v4.35.0), on 2026-12-02.
Three independent design assessments informed the adopted boundary. Their source
investigations and this report ran no Lean elaboration, build, benchmark or author
trial. Existing declarations below are inspected source facts; proposed signatures,
proofs and controls remain implementation obligations. Report acceptance requires
independent Standards/Spec review; #572 completion also requires an actionable
construction issue. Neither condition implies completion of #555.

## Domain and primary-source hypotheses

The retained application is SH(Y) for every separated finite-type R-scheme Y and
its complex base change, with arbitrary motivic spectra as coefficients, smash
product and sphere unit. Proper f,g give the Künneth benchmark K; separated
finite-type f gives exceptional-Hom H. The selected real-to-complex comparison
runs over every such Y. No rationalization, orientation, constructibility or
dualizability restriction is introduced for these benchmarks. Purity, biduality
and Betti comparisons need their own precisely stated contracts.

[Cisinski–Déglise, arXiv v4](https://arxiv.org/pdf/0912.2110v4), Example 1.4.3
(printed p.28), takes noetherian finite-dimensional schemes. Example 2.4.48 and
Theorem 2.4.50 (pp.77–79) supply the motivic SH example and exceptional adjoints
for separated finite-type morphisms, proper comparison, BC, PF and Hom
isomorphisms. Smooth purity uses Thom objects; the oriented Tate formula is a
separate specialization. Remark 2.4.51 explains the extension beyond Ayoub's
quasi-projective case. The SH example cites Ayoub's compact generation and
localization results; those are distinct inputs, not alternative names for the
whole six-operation theorem. The original R/C bases satisfy this geometric scope.

[Ayoub, Volume I](https://www.numdam.org/item/AST_2007__314__R1_0.pdf), §§1.3.5–1.4.1,
pp.70–71, works over a quasi-compact separated base, not necessarily noetherian.
Its category consists of quasi-projective finitely presented schemes: either
immersions into finite projective space, or Grothendieck's convention when the
base admits an ample family of line bundles. This framework alone does not cover
all separated finite-type maps in the retained benchmark; the CD extension matters.

[Ayoub, Volume II](https://www.numdam.org/item/AST_2007__315__1_0.pdf), Definition
4.4.23, requires left-proper, cofibrantly presentable stable coefficient model
categories, weak equivalences stable under finite coproducts, and a specified set
of homotopically compact generators. Example 4.4.24 includes spectra and module
complexes; §4.5.2 adds symmetric monoidal model structure. Definition 4.5.52
stabilizes using a cofibrant replacement of the affine-line/multiplicative-group
cofiber. Section 4.5.5 specializes to symmetric circle spectra or complexes over
a commutative ring. These routes must remain distinct: modules do not replace
sphere coefficients. Corollary 4.5.44 (p.344) proves localization conservativity
and the closed-immersion counit comparison; Theorem 4.5.67 (p.356) proves compact
generation for noetherian finite-dimensional X. Definition 4.4.1 starts with a
small indexing category, and §4.5 uses small diagram categories. These statements
provide no resizing principle or checked small presentation of Lean's native site.
The original PDFs and their extracted text were inspected, superseding the earlier
research notes' browser-access limitation.

[Hoyois, October 22, 2024](https://hoyois.app.uni-regensburg.de/papers/equivariant.pdf),
§§3.2–3.4 and 6.1–6.2, constructs motivic spaces, spectra and exceptional operations.
Equations (6.14)–(6.17) retain presentable higher categories and module structure
through a correspondence extension with proper 2-morphisms and compactifiable
outgoing legs. Theorem 6.18 and Remark 6.21 (pp.51–53) extend to qcqs schemes
with finite discrete G over Z[1/|G|], and separated finite-type exceptional maps.
For trivial G no coefficient inversion is imposed. The indexing category uses
all smooth finitely presented schemes. This supports the full original domain,
beyond the paper's initial quasi-projective presentation. It is a mathematical
target, not a local instance or a supplied choice of every Lean transport path.

[Morel–Voevodsky](https://www.math.ias.edu/vladimir/sites/math.ias.edu.vladimir/files/A1_homotopy_with_Morel_published.pdf),
§2.3 and §3.1–3.2 (pp.85–118), uses the smooth finite-type Nisnevich site with
the affine line as interval. Its simplicial homotopy theory and interval
localization distinguish algebraic-interval homotopy from simplicial homotopy.
This grounds the geometric precursor; ordinary sheafification is not the required
homotopical localization. The small-site conventions in these constructions must
be implemented through explicit universe choices or proved replacement equivalences.

## Native inventory

Paths beginning `Mathlib/` refer to the pinned dependency. The table abbreviates
that prefix. Named APIs were inspected, not newly elaborated by this report.
A missing construction means no suitable declaration was located in the inspected
source; it is not a claim of mathematical impossibility.

| Layer | Actual reusable declarations | Construction still needed |
|---|---|---|
| Schemes | `AlgebraicGeometry/Scheme.lean`: `Scheme`, `Scheme.Spec`; `Pullbacks.lean`; `Morphisms/Smooth.lean`: `Smooth` and composition/base-change instances; `Morphisms/FinitePresentation.lean`: `LocallyOfFinitePresentation`; `FiniteType.lean`: `LocallyOfFiniteType`; `Separated.lean`: `IsSeparated` | Bundle smooth finitely presented objects with global qc/qs conditions and all base-preserving morphisms; derive local finite presentation from smoothness. Recover the original separated finite-type bases. |
| Indexed geometry | `CategoryTheory/MorphismProperty/Comma.lean`: `MorphismProperty.Over`, `Over.forget`, `Over.Hom.mk`; `OverAdjunction.lean`: `Over.map`, `Over.pullback`, `Over.pullbackComp`, `Over.mapPullbackAdj` | Instantiate the geometric predicate and derive coherent base change; postcomposition is only available when the base map preserves the chosen predicate. |
| Affine line | `AlgebraicGeometry/AffineSpace.lean`: `AffineSpace`, `homOfVector`, `homOverEquiv`, `coord`, `hom_ext`, `map`, `map_id`, `map_comp`, `isPullback_map`, finite-dimensional smooth instances | Relative zero/one, multiplication, contraction and presheaf transport with public observations. |
| Sites | `AlgebraicGeometry/Sites/Small.lean`: `smallGrothendieckTopology`, `smallPretopology`; `Sites/Etale.lean`; `CategoryTheory/Sites/MayerVietorisSquare.lean`: `GrothendieckTopology.MayerVietorisSquare` | Actual Nisnevich distinguished squares or residue-field splitting covers, pullback/composition closure and equivalence of presentations. The generic square API assumes a topology. Full-source searches found only a Nisnevich mention in its documentation, no scheme Nisnevich construction. |
| Presheaves/enrichment | Functor categories; `AlgebraicTopology/SimplicialCategory/Basic.lean`: `SimplicialCategory.sHom`, `sHomComp`, `homEquiv'`, `sHomFunctor`; `SimplicialCategory/SimplicialObject.lean`: actual enrichment of simplicial objects | Expose simplicial presheaf presentation via currying and prove enriched representable evaluation; distinguish raw mapping simplicial sets from derived mapping spaces. |
| Quasicategories | `Quasicategory/Basic.lean`: `Quasicategory`, `hornFilling`; `SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.lean`: internal-Hom inner-fibration instances, and line 157 instance `[Quasicategory X] : Quasicategory ((ihom A).obj X)` | Chosen coherent transformation data, higher correspondence source/target and localization/presentability. **Correction to earlier inventory:** internal-Hom closure is already proved, despite older `StrictBicategory.lean` future-work prose. |
| Ordinary higher shadow | `Quasicategory/StrictBicategory.lean`: `QCat`, `QCat.catEnrichedOrdinaryCategory`, `QCat.forgetEnrichment.equiv`, `QCat.strictBicategory` | This applies `hoFunctor` to enriched homs. Preserve original sHom before this step; no recovery of all higher paths from its 2-cells is available. |
| Homotopical algebra | `AlgebraicTopology/ModelCategory/Basic.lean`: model-category interface; cylinder/path/homotopy and derivability modules; `CategoryTheory/SmallObject/Construction.lean`; `SimplicialSet/CategoryWithFibrations.lean`: scoped cofibrations/fibrations in `modelCategoryQuillen`; horn/anodyne and pushout-product results | Searches did not locate a full `ModelCategory SSet` instance. Verify weak equivalences/factorizations before estimating model localization. Namespace `modelCategoryQuillen` alone does not establish that instance. |
| Localization | `CategoryTheory/Localization/Construction.lean` formally inverts a morphism class; `Localization/Bousfield.lean`: `ObjectProperty.isLocal` tests bijections of ordinary hom sets; transfinite localization modules | Homotopical localization retaining mapping spaces, existence/accessibility, Nisnevich descent and A¹ localization, with monoidal compatibility. Ordinary localization is not enough. |
| Adjoint operations | `CategoryTheory/Functor/KanExtension/Adjunction.lean`: `lanAdjunction`, `ranAdjunction`; existing limits/colimits and ordinary adjunction/mates | Derived/higher adjoints, presentability and descent to localized/stable fibers; no geometric exceptional functor follows from a generic Kan-extension API. |
| Stabilization/monoidal SH | Native monoidal closed functor categories and ordinary monoidal localization infrastructure | Pointed motivic spaces, sphere inversion/spectra, stable mapping spectra, symmetric monoidal localization, closedness and indexed coherence. No motivic spectrum/stabilization construction was located; similarly named spectral objects are not spectra. |
| Exceptional operations and laws | conaled `SquareKit/ExceptionalHomTransport.lean`, `ClosedComparison.lean`, existing K/mates/span APIs | Actual compactification, independence/coherence, purity/gluing, proper and exceptional BC/PF in the constructed model; instantiate laws only after proving them. |
| Cubical higher data | conaled `Internal/Cubical/CartesianDimensions.lean`: all finite cube dimensions; `CartesianFilling.lean`, selected univalence/composition/filling modules; `CocycleHigherNonzero.lean`: `secondIdentity_no_erasure`; finite coherence modules | Construct full category/correspondence semantics with noninvertible arrows, mapping spaces, localization and stable monoidal fibers, plus comparison to the motivic construction. Existing non-erasure is useful evidence, not that entire model. |


The direct enriched alternative also has native support:
`CategoryTheory/Enriched/FunctorCategory.lean` constructs `diagram`,
`HasEnrichedHom`, `enrichedHom`, `enrichedHomπ`, enriched composition and
precomposition using ends. It must be compared with the simplicial-object route
on enriched representable evaluation before selecting internal machinery.
`Functor/FunctorHom.lean` records the universe maxima of parameterized natural
transformations. `MorphismProperty/OverAdjunction.lean` distinguishes pullback
along arbitrary base maps from postcomposition requiring the object predicate.

## Universe and representation contract

For an index C with object level a and hom level b, retain an independent value
parameter v and a separately tracked mapping-object level. Values in
`Type (max a b v)` are a conservative starting proposal for colimit-capable
constructions, not an already elaborated signature. Do not assert that
`Scheme.{u}` is small in u. Print and check the actual levels of Sm(S), its
presheaves, enriched homs, explicit Yoneda lifts and the later Kan adjunction
before formal implementation grows around them. The coefficient parameter stays
free; no finite selection of schemes or fixed coefficient universe is acceptable.

A smaller presentation needs a proof of essential smallness and a recovery
equivalence preserving representables and operations. Remaining with larger
universes needs adequate accessibility/colimit proofs before localization.
Universe enlargement and its recovery comparisons remain obligations under
either route. No kernel change or implicit resizing is proposed.

Use one public presentation `Sm(S)ᵒᵖ ⥤ SSet`. At implementation time compare
native enriched functor-category ends with simplicial objects in presheaves,
transported by currying, on the **same discriminating theorem**:

`Map(yX,F) ≅ F(X)` as simplicial sets, with the necessary explicit lifts.

Require naturality in X and F, preservation of faces, degeneracies and composition,
and recovery of constant coefficients K in every degree. Select the internal
construction that proves this theorem and the stated universe obligations with
reusable native machinery; record the actual elaboration evidence. No selection
between those internal implementations has yet been executed. Geometric callers
must not reconstruct ends or currying. This choice does not select the complete
higher foundation.

## M0: actionable construction specification

**Construct the relative A¹ interval and enriched representable evaluation over
smooth finitely presented schemes.** This is the adopted next boundary. It ends
at coherent geometric pullback and representable transport; ordinary left Kan
extension on all presheaves is the immediate successor M0K.

Dependencies are the native scheme, affine-space, pullback, functor-category and
simplicial-enrichment declarations above. Expected deliverables are a reusable
smooth-site/enriched-presheaf interface, actual relative-interval constructors,
public checked consumers and a source-backed implementation report. The following
acceptance criteria specify the mathematical work rather than proposed Lean names.

1. Construct Sm(S), the full category of smooth finitely presented native S-schemes,
   with **all S-morphisms**. Use smoothness with global quasi-compactness and
   quasi-separatedness; derive local finite presentation from smoothness, adding
   a proved native adapter if needed. In `MorphismProperty.Over P Q`, Q is top.
   Prove the predicate's closure used in geometric reindexing. The represented
   consumer quantifies over X in Sm(S). Smoothness alone does not imply this
   membership: an infinite disjoint union over a nonempty base need not be
   quasi-compact. The elementary affine-line construction can still be defined
   over any native scheme. These facts do not narrow the original R/C bases.
2. For arbitrary f:T→S construct b_f:Sm(S)→Sm(T) from native pullbacks. Derive
   identity/composition comparisons and their unit/triple coherence through
   pullback projections. Retain the actual comparison isomorphisms; independently
   chosen pullbacks need not be definitionally equal. Postcomposition is not a
   substitute for this arbitrary-base construction.
3. Construct the public simplicial-presheaf category and prove the full enriched
   representable evaluation contract above. Include arbitrary constant simplicial
   coefficients K and a specialization K=Δ[1] retaining its nondegenerate edge.
   This detects loss of positive-degree simplices that discrete representables
   alone would miss. Raw enrichment need not be Kan and is not a derived mapping
   space or the later full higher non-erasure theorem.
4. Construct the discrete simplicial representable I_S of A¹_S, zero and one
   sections, and multiplication from native affine-space maps and sections.
   Derive the interval laws rather than accepting them as fields. On test
   sections multiplication is (a,t)↦a·t. Its endpoint equations are zero at t=0
   and identity at t=1; also derive the second unit/zero equations, associativity
   and commutativity from section algebra. Prove presheaf naturality.
5. For every X in Sm(S), without an affine assumption on X, construct the product
   contraction `((x,a),t) ↦ (x,a·t)` of y(X×_S A¹_S). Prove representable/product
   recovery, both endpoint equations and fixation of the zero section. Show
   compatibility with arbitrary base change, identity, composition and the
   comparisons from item 2. The R→C example must specialize these same maps and
   observations. No exceptional operations or localization records belong in
   this consumer's assumptions.
6. Over Spec R distinguish zero and one by their coordinate values. Deduce that
   A¹→Spec R is not an isomorphism, and transfer the rejection through fully
   faithful Yoneda. Preserve the empty-base positive construction without an
   invalid distinctness assertion. The contraction is parametrized by I_S,
   **not** a simplicial Δ[1] homotopy before localization. A useful additional
   control is that the distinct points have no simplicial edge in this discrete
   representable; this must be proved if claimed.
7. Elaborate independent universes first; then perform EDD statement review and
   checked generic, real-to-complex, enrichment and rejection consumers. Use
   unchanged resource limits, focused checks, the integrated build/proof audit
   and independent Standards/Spec review. Supply no motivic axioms, admissions
   or caller-provided final equalities. The current report has not run these checks.

## M0K: immediate Kan-extension successor

For b_f above, restriction along b_fᵒᵖ is
`R_f:sPSh(T)→sPSh(S)`. Construct its left adjoint
`L_f=Lan(b_fᵒᵖ):sPSh(S)→sPSh(T)` at the selected levels. Prove actual existence
of the pointwise colimits over costructured-arrow categories; a caller assumption
`HasLeftKanExtension` does not discharge this construction. Prove the adjunction,
`L_f(yX) ≅ y(b_f X)` naturally, identity/composition comparisons and unit/triple
coherence from the universal property. Recover M0's interval and geometric
observations. Include a nonrepresentable consumer, for example a coproduct with
its injections and universal property, so representable transport alone cannot
satisfy acceptance. Check the same universe and audit requirements as M0.

Neither restriction nor this ordinary left adjoint has yet descended through
Nisnevich/A¹ localization. Calling restriction motivic inverse image reverses its
direction. The successor must keep the distinction explicit in names and examples.

## Dependency graph to K, H and higher transport

```mermaid
flowchart TD
  M0["M0: native smooth indexing, enriched representables, relative A1"] --> K0["M0K: constructed ordinary Kan adjunction"]
  M0 --> N["M1: actual Nisnevich geometry"]
  M0 --> H0["H0: concrete full higher mapping semantics"]
  K0 --> L["M2: space-valued presheaves and Nisnevich/A1 localization"]
  N --> L
  H0 --> L
  L --> S["M3: pointed stabilization, sphere and mapping spectra"]
  S --> G["M4: indexed geometric adjoints, smooth BC/PF"]
  G --> E["M5: exceptional operations, compactification, purity/gluing"]
  E --> TH["H1: higher correspondence action and selected T-H pasting"]
  H0 --> TH
  TH --> R["Recover canonical ordinary K/H and transport"]
  E --> D["M6: sourced duality and Betti benchmarks"]
  R --> A["Frozen independent author trials"]
```

M1 constructs residue-field splitting covers or distinguished squares, proves
pullback/composition stability and the required presentation comparisons, with
a genuinely Nisnevich example and an étale cover failing the residue condition.
Generic small-site APIs alone are insufficient. Its geometry and H0's mapping
semantics are parallel branches; neither is discharged by the affine-line example.

M2 constructs homotopical localization with a universal property on full mapping
spaces, using a proved model structure or higher accessible localization. M3
constructs pointed objects, sphere inversion/spectra, stable mappings and symmetric
monoidal closed structure. M4 constructs actual indexed pullback, its right
adjoint and smooth left adjoint, with monoidal/module coherence and BC/PF.
M5 supplies compactification and independence/coherence, gluing/purity, exceptional
adjoints and their BC/PF over the original separated finite-type maps. These stages
must establish applicability of the existing abstract theorems; an opaque
six-operation laws record cannot skip them. Each stage needs its own concrete
consumer and bounded implementation specification before work begins.

## Full higher routes and adoption gates

The native simplicial route reuses the presheaves and their enriched homs. A model
presentation still owes weak equivalences, required factorizations, local/stable
structures and derived mapping objects. Direct higher accessible localization is
an alternative with its own presentability and higher-colimit prerequisites.
Quasicategories present categories of objects and noninvertible maps; Kan spaces
are their mapping spaces and the eventual presheaf values. Internal-Hom closure
for quasicategories does not supply the missing Kan/presheaf model structures.

A concrete infinity-cosmos can organize that same native model rather than replace
it. [Riehl–Verity, Definition 1.2.1, §1.3 and Lecture IV](https://math.jhu.edu/~eriehl/scratch.pdf)
retain enriched homs and fibration/cotensor structure while developing adjunctions
and modules. Taking the homotopy 2-category is a further operation. Use it for
formal reasoning while retaining the source higher data. A concrete instance and
an enriched consumer are required before adopting a cosmos interface here. No
external formalization has been imported or audited as a pinned dependency.

The cubical route remains viable, with an additional comparison obligation.
[Doherty–Kapulkin–Lindsey–Sattler, §1.2](https://arxiv.org/pdf/2005.04853) constructs
cubical higher-category models using faces, degeneracies and connections and
compares with the Joyal model. The local Cartesian cube category instead uses
variables/endpoints, permits repetition and permutation, and has no connection
constructors. A proved bridge is required; shared terminology supplies none.
Existing local selected second-identity non-erasure is useful evidence but does
not construct directed correspondence semantics, stable fibers or motivic SH.

[Scholze, Definitions 2.3–2.5 and Lectures III–IV](https://people.mpim-bonn.mpg.de/scholze/SixFunctors.pdf)
supplies higher correspondence vocabulary and construction principles. Applying
those principles requires the actual model and its hypotheses. The adopted M0
boundary selects none of the complete higher routes. Compare them on noninvertible
maps and a selected higher witness carried through composition, whiskering and
threefold reassociation, with an observation detecting erasure. A proposed test
is a Dold–Kan object from Z concentrated in degree two; its mapping interpretation,
Kan properties and separation theorem remain to be constructed. This test does
not restrict the eventual coefficients to additive ones.

H1 must construct actual selected T-H paths between canonical composites and
specified higher cells comparing sequential and pasted transport, retaining
counit, evaluation, PF and closed-comparison paths. A uniform construction must
control all dimensions; a finite list of coherence cells is insufficient.
Stable mapping spectra, module actions and adjoint coherence remain part of this
contract. Passing to components must recover the published ordinary map square
and inverse-H square with their canonical endpoints; conjugation still needs its
separate endpoint invertibility hypotheses. Preserve native K/client assumptions.

## Retained work and completion boundary

The [ordinary transport report](ordinary-exceptional-hom-transport.md) records the
published ordinary milestone; no ordinary implementation is pending here.
The parent still owns full higher interpretation, chosen paths/pasting, mapping
spaces/spectra and module/adjoint coherence; constructed motivic applicability;
purity/Thom twists and localization; sourced constructible biduality and Betti
comparisons with exact additional hypotheses; and frozen independent author trials
under #604/#235/#117. Arbitrary-coefficient H/K implies no arbitrary biduality.

Acceptance of this planning report and creation of the M0 construction issue can
complete #572's planning deliverable. M0, M0K and every subsequent construction
remain unimplemented by this report. Successful finite examples, source inspection
and a paper applicability proof do not close those obligations or measure author
productivity.
