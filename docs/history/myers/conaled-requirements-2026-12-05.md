# Conaled requirements for the Myers source, model and orbifold bridge

**Prepared:** 5 December 2026 (UTC).  
**Purpose:** one standalone collection of the current reference-work requirements, their existing owners, delivery criteria and mathematical boundaries.  
**Dispatch status:** these proposed briefs have not been sent, assigned or commissioned in this session. No GitHub issue, comment, message, branch or assignment has been created or edited. Uploading this document is not an instruction to resume upstream work or permission for a GitHub write.

The reference pin used for this assessment is [`f2ff5bece27786523d97863f225f0100f594c804`](https://github.com/VladimirMarko/conaled/commit/f2ff5bece27786523d97863f225f0100f594c804), committed on 4 December 2026 at 07:27:00 UTC. It was resolved and rechecked during the 5 December review. The supplied selected reference tree contains 351 verified files. This assessment does not claim a fresh full Lean build or a transitive proof audit of the whole repository.

This export consolidates the current `math/conaled.md` handoff and the additional still-relevant requirements retained elsewhere in that same owner. The detailed current brief is reproduced below, followed by the retained conditions that a first-section-only export would miss. Older issue observations in the appendix are explicitly qualified. They are not new assertions that every historical issue remains open.

## 1. Requirements register and intended order

The immediate priorities are the constructive source admission and actual quotient comparison, the scalar/model decision, and the concrete modal/crisp instance. The non-set coherence and higher-completion work supplies separate higher interfaces. The geometric continuation stays with its existing owner.

| Work package | Existing owner or proposed routing | Required output | Dependency and status |
| --- | --- | --- | --- |
| Constructive finite-subobject source admission | [#746](https://github.com/VladimirMarko/conaled/issues/746), within the end-to-end [#724](https://github.com/VladimirMarko/conaled/issues/724) comparison | An explicitly admitted source fragment, interpretation in arbitrary smooth slices and substitution theorem; arbitrary proposition subobjects and truncated witnesses remain constructive | Existing contract. Prerequisite to the exact #747 source theorem. |
| Actual quotient identity and kernel-pair comparison | [#747](https://github.com/VladimirMarko/conaled/issues/747), following #746 and under #724 | Actual maps to the existing chart-arrow family, both inverse laws, inverse-label computation, all-parameter restriction and descent, and the correctly interpreted finite-subobject consequence | Reuse existing chart-arrow and original-site completion APIs. Elementary label algebra is already available. |
| Exact Kock/scalar model decision and qualified properness | [#748](https://github.com/VladimirMarko/conaled/issues/748), coordinated with #724 | Prove the precise internal finite-tuple clause with its negation/local-existence semantics in the chosen model, or exhibit the exact failed stage/cover; combine with KL only under proved common hypotheses | A precise negative result is an acceptable decision deliverable. A nondegenerate model of the unchanged incompatible joint package is not a feasible requirement. |
| Concrete modal/crisp, cubical and universe instance | Proposed reference brief for the [#36](https://github.com/VladimirMarko/conaled/issues/36)/[#289](https://github.com/VladimirMarko/conaled/issues/289) capability owners, coordinated with [#688](https://github.com/VladimirMarko/conaled/issues/688) where needed | The chosen smooth/formal site and actual adjunctions, admitted universes and cubical operations, crisp judgments, the uniform Flat–Path equivalence, and source substitution/fundamental preservation | Proposed, not dispatched. General existence theorems are available; the concrete instance and source adapter are the missing work. |
| Native dependent pasting without a set-carrier premise | Proposed extension of the inspected [#701](https://github.com/VladimirMarko/conaled/issues/701) layer, routed through the existing native capability owners | Actual dependent associator, four boundary computations, mapped-image square, substitution comparison and a non-set acceptance client, in both native cubical models | Proposed, not dispatched. Existing finite set-carrier coherence is delivered and should be reused. |
| Higher completion with real overlaps | [#721](https://github.com/VladimirMarko/conaled/issues/721), coordinated with [#744](https://github.com/VladimirMarko/conaled/issues/744) and [#745](https://github.com/VladimirMarko/conaled/issues/745) | Extend the finite example to nonempty pairwise/triple overlaps and longer restriction chains, preserving the actual unit, all-cover descent, maps, transformations, modifications and both recoveries | Existing programme plus a concrete proposed overlap client. General small-site completion and hyperdescent remain separately stated later goals. |
| Geometric tensor, anafunctor and Morita continuation | [#722](https://github.com/VladimirMarko/conaled/issues/722), with #724 for qualified properness | Actual balanced smooth tensor, coherence, transformations/common refinements/composition, and the specified nontrivial geometric controls | Existing owner. Its delivered fixed-pair object/map and principality comparison should not be rebuilt. |

The public [#743](https://github.com/VladimirMarko/conaled/issues/743) record observed during the review reports an owner-requested upstream pause. That observation is recorded here without issuing a resume instruction or claiming access to preserved private work.

### How to read the requirements

- **Reuse** means a relevant interface is present at the inspected pin within the stated scope. It does not mean that its Lean proof has been rerun locally or that acceptance transfers to Agda.
- **Required** describes the concrete mathematical deliverable and its hypotheses. It is not permission to introduce the desired conclusion as an interface field.
- **Proposed** means a brief prepared for possible commissioning. It has not been dispatched.
- **Consumer-selected** means the retained interface becomes a requirement when the corresponding concrete consumer is chosen. Its older issue status must first be reconciled with subsequent delivery.
- Source reflection and native checker performance remain local Agda responsibilities. Reference work should supply explicit mathematical constructions and reusable interfaces; it cannot certify Agda source by citation.

## 2. Detailed current brief, exact interfaces and primary references

The following is the complete current assessment section of the handoff. Its local native status is included so the reference work can target the actual remaining obligations. Numbers such as 192 or 490 in that status describe local source closures or implementation sizes; issue numbers are written with `#`.

On5December2026, read-only connected GitHub review resolved and rechecked
`master` at **f2ff5bece27786523d97863f225f0100f594c804**, committed
**2026-12-04T07:27:00Z**. The user explicitly requested this pin refresh.
It replaces ec4949a94ed70084d70f5b273fb0cc6dca8b2647 and is148commits ahead,
zero behind. The compare API returned a capped300-file list; it was not used
as a complete changed-path inventory. Bounded untruncated Git-tree reads
instead verified every selected path, blob identity and size.

All271 old selected paths are retained:83 unchanged,188 changed,80 additions.
The current351 selected files total4,808,656bytes. Their Git blob map and
SHA256 tree digest `c5944edde053ccd2719e3499aaab5163e216c256e1385130bb18cb5a18e05a78`
are owned by environment.json. The selected Lean toolchain is v4.35.0.
This is a source/reference refresh, not a complete Lean checkout, local Lean
build, exhaustive transitive proof audit or transfer of acceptance to Agda.
Every other environment field, including Agda2.8.0.2, Cubical0.9 and the
separate Mathlib/native/runtime pins, matches the restored744 archive.

**Commission status: none issued.** No issue, comment, upstream message,
assignment or branch was created or edited. The existing #746→#747, #748,
#722 and #721 scopes should be reused. The new non-set native pasting and
specific modal-model briefs below are proposals for the #36/#289 capability
owners, coordinated with #688 where cross-model comparison is involved.
They have not been dispatched. The fresh public #743 record reports an
owner-requested upstream pause on4December; this review does not resume
those workers or claim access to their private work.

### Practical requirements for the local bridge

The exact ordinary J and cong reconstructions retain whole reflected Definition
agreement. Their focused17 Cubical integration passed in748. The complete192
semantic consumer now also passes:8.483s/RSS686,628KiB,guard success and exact
current closure. It constructs the actual finite gap-base declaration's
context,type,body,both named endpoints and current J substitution action.
The local binder/scope/carrier corrections preserve all original meanings.
This finite source interpretation does not supply general source soundness,
crisp/modal universes or a smooth/higher model.

The complete50 model consumer remains pending after two concrete experiments:
generic33 with191 took600.037s/RSS6,731,892KiB; the canonical75/193 explicit-map
form took600.010s/RSS6,871,552KiB. Both retain the unchanged148 consumer and
chosen inverse computation. The old191 profile measured declaration cost;
current193 internal-phase profiling is prepared but unexecuted. No cause or
performance solution is claimed. Exact source and diagnostic owners retain
the complete evidence and arguments.

Higher coherence retains the complete original234 square and sixteen further
full drafts reducing original223 to exact299/181 initial comparisons. The
100-source prerequisite remains negative after a warm600.025s attempt with
nine prerequisite finishes; new Right115 is still unreached. Four latest
drafts are independently unreviewed and all new higher drafts are native
pending. Actual chosen paths,initial adapters,arbitrary counits and both
appends remain; no set-level uniqueness is substituted for their comparisons.

The full native Weil/RealFlat/KL/crystalline package has a checked conditional
incompatibility. A nondegenerate model preserving all of those unchanged
hypotheses cannot be supplied by a new reference. The positive commission
must name the revised fragment and prove its retained semantic assumptions.
Ordinary finite source denotation alone does not give the source fundamental
theorem, univalent universes, crisp/modal rules or smooth/higher descent.
`DPProper`, `Compact.ProperData` and external `IsProperMap` remain distinct.

### Source reflection: primary implementation references

The [Agda2.8.0.2 Reflection manual](https://agda.readthedocs.io/en/v2.8.0.2/language/reflection.html)
and tagged [Unquote.hs](https://github.com/agda/agda/blob/v2.8.0.2/src/full/Agda/TypeChecking/Unquote.hs),
[Quote.hs](https://github.com/agda/agda/blob/v2.8.0.2/src/full/Agda/TypeChecking/Quote.hs)
and [ReconstructParameters.hs](https://github.com/agda/agda/blob/v2.8.0.2/src/full/Agda/TypeChecking/ReconstructParameters.hs)
explain the concrete reflection/reconstruction boundary. Static source review
shows reconstruction before later visible-clause filtering; the successive measured
phase traces identify actual J and cong, not a particular generated clause. Related
[Agda#8853](https://github.com/agda/agda/issues/8853) is closed and addresses an
IApply reconstruction crash; it is not evidence that this IUniv/Setω failure
is fixed. No compiler pin was changed.

### Further primary implementation references

The complete [Agda2.8.0.2 abstract-definition documentation](https://agda.readthedocs.io/en/v2.8.0.2/language/abstract-definitions.html)
specifies exactly which bodies can unfold in an abstract scope and requires
complete signatures. It supports the local use of a checked abstract proof
together with an explicit computation theorem. It does not predict whether
that boundary is the expensive part of a particular instantiated consumer.
The actual33/191/148 full50 check now timed out600.037s/RSS6,731,892KiB;
therefore sealing only the generic proof has not cleared this measured gate.

The pinned [Conversion.hs](https://github.com/agda/agda/blob/v2.8.0.2/src/full/Agda/TypeChecking/Conversion.hs)
was fetched at its exact tag,Git blob69423e2c11b6f35bc5eee2d502cf2830efbc005a.
It offers implementation locations for a future focused conversion diagnostic;
no cause of the local inverse cost follows merely from reading this source.
The controlled explicit-map alternative removes whole-Iso arguments from one
application while retaining a generic equality to the existing selected path.
It has independent source/API PASS,but its whole75/193/148 gate also timed out600.010s; no performance improvement is inferred.

[Agda#8090](https://github.com/agda/agda/issues/8090) is a primary developer
report of cost in compiler-generated Cubical left-inverse machinery. It is a
different measured workload from our actual kernel-pair inverse declaration.
It is not a diagnosis of this local bottleneck, a justification for disabling
Cubical support, or evidence that changing our compiler pin would fix it.

[Agda#8754](https://github.com/agda/agda/issues/8754) records a concrete pair-path
composition example: its componentwise comparison needs an explicit filler
under the reported unmodified compiler, while the proposed generator patch
would make that example reflexive. The reported test used master commit
b9097ba1608d3f564e0e2b8d20ac73ff63374757 on14September2026,not our2.8.0.2 kit.
The live issue and all six comments were read on5December2026. Its discussion
links the earlier#5885 and a proposed#8755 change. No result or patch from that
discussion was built or imported here.

This is a useful reference for the non-set pasting brief: retain actual chosen
fillers and transport corrections instead of assuming that arbitrary Sigma
path composition is judgmentally the componentwise expression. It is not
the needed local higher-coherence proof itself. Our source/API reviews must
continue to inspect the particular paths supplied by the pinned library.
No compiler, Cubical, native runtime or helper pin was changed, and no issue,
comment, message or commission was sent to either upstream repository.

### Delivered interfaces and their limits

| Interface at the immutable pin | What can now be reused | Boundary to preserve |
| --- | --- | --- |
| `OriginalSiteStackification.presentationPseudofunctor`, `unit`, `presentationIsStack`; `OriginalSiteStackificationReflection.universalEquivalence` | Completion of a native prestack on its original Grothendieck site, its actual strong unit, arbitrary-cover effective descent, and full categories of strong transformations and all modifications | Ordinary stack descent is established. This does not assert hyperdescent or identify the original site with the sheaf-parameter site. Empty and genuinely joint covers are retained. |
| `OriginalSiteStackificationComposite.originalCompletion`, `originalUnit`, `originalHomMap`; `OriginalSiteStackificationCompositeReflection.originalUniversalEquivalence` | Homwise correction followed by object descent for an arbitrary native category-valued pseudofunctor, with explicit common universes and actual unit precomposition | The raw unit's hom map is locally bijective. Pointwise faithfulness/fullness is not asserted for arbitrary uncorrected input. |
| `SheafGroupoid.OriginalSite.unit`, `unitFullyFaithful`, `localPresentationSieve_mem` | Actual regular-bundle unit and a covering sieve of local regular presentations, obtained at generic sections of sheafified representables | No subcanonicality, base pullbacks, nonempty-cover premise, or global torsor section is assumed. |
| `SheafGroupoid.OriginalSite.Descent.descendedPrincipal`, `descentRecoveryIso`, `descent_essSurj` | Direct original-site principal-bundle descent with derived action, principality, local surjectivity and coherent native recovery | The section comparison alone is not being used as a substitute for descent. |
| `SheafGroupoid.OriginalSite.comparison`, `comparisonUnit`, `comparisonEquivalence`, `completionEquivalence`, `universalEquivalence` | Coherent equivalence between original-site completion of the represented prestack and original-site principal bundles; both actual units agree by an invertible modification; all equivariant arrows are retained | This compares the specified restricted pseudofunctors, not every sheaf-parameter stack or an unrestricted higher-stack theory. |
| `SmoothNativeBibundle.Bibundle`, `Map`, `Map.inverse`; `Recovery.bibundle`, `counitMap`, `recoverMap`; `Comparison.unit`, `unit_counit`, `counit_unit` | Primitive commuting smooth actions, arbitrary represented-base sheaf-bibundle recovery, all smooth biequivariant maps, natural structured recovery, both triangle equations | The supported geometry is Type-sized, finite-dimensional, real, boundaryless and étale. It does not silently add Hausdorffness, second countability, a nonempty total space, equal source/target dimensions or a surjective right anchor. |
| `SmoothNativeBibundle.Principality.leftPrincipal_iff` | Native left principality iff sheaf left principality | The native hypothesis contains an actual surjective étale anchor and unique left arrows. This genuine smooth-cover clause must remain visible. |

The first five rows are documented and exposed by
[original-site-stackification.md](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/docs/research/original-site-stackification.md),
[OriginalSiteStackificationRepresented.lean](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/OriginalSiteStackificationRepresented.lean),
[SheafGroupoidOriginalSite.lean](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/SheafGroupoidOriginalSite.lean), and
[SheafGroupoidOriginalSiteNative.lean](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/SheafGroupoidOriginalSiteNative.lean).
The last two rows were checked against the complete declarations in
[SmoothNativeBibundle.lean](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/SmoothNativeBibundle.lean),
[SmoothNativeBibundleRecovery.lean](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/SmoothNativeBibundleRecovery.lean), and
[SmoothNativeBibundlePrincipality.lean](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/SmoothNativeBibundlePrincipality.lean).

### Exact kernel-pair and label alignment

The Agda action groupoid uses an arrow from `x` to `y` with label `h` and equation
`act h x = y`. Its native completion path decoder therefore has a label
`λ(p)` with this same orientation. The new complete local drafts prove

```
λ(refl) = 1
λ(p · q) = λ(q) * λ(p)
λ(sym p) = inverse (λ(p))
restrict (λ(p)) = λ(cong quotient-restrict p).
```

Here `p : x = y`, `q : y = z`; composition first follows `p`, then `q`.
The drafts use actual completion maps and both inverse laws. The current75/193/148
kernel-pair construction separately retains the context's padded endpoint
comparison paths. A direct label-restriction equation does not replace that
whole inverse-map naturality proof.

Conaled's `SheafActionQuotient.chartArrowEquiv x y` identifies a chart arrow
with `{g : T → G̲ // act(g,y) = x}`. Its regular torsor uses right translation.
Consequently its chart label is **the inverse of the Agda/classical action-arrow
label**, not the same label. This is explicit in
[`SheafGroupoidCompletion.quotient_label`](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/SheafGroupoidCompletion.lean).

For a prospective comparison `F`, the required computation is
`arrowLabel (F p) = inverse (λ p)`. It gives the correct noncommutative square:

```
arrowLabel (F(p) ≫ F(q))
  = inverse (λ p) * inverse (λ q)
  = inverse (λ q * λ p)
  = inverse (λ(p · q)).
```

The first equality is the already proved
`SheafActionQuotient.arrowLabel_comp_apply`; its identity, inverse and arbitrary
restriction companions are also already present in
[SheafActionQuotientLabels.lean](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/SheafActionQuotientLabels.lean).
The chart equivalence, both inverse laws and its actual equation-bearing
subtype are in
[SheafActionQuotient.lean](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/SheafActionQuotient.lean).

Thus there is no missing external elementary label algebra to commission.
The missing statement identifies the **interpreted source identity map** with
these existing actual maps. The source/model semantics, its naturality and its
admitted source rules must be constructed; matching formulas across Agda and
Lean is not that theorem.

There is also a necessary sheaf boundary. The local Agda presheaf-action
construction allows arbitrary group and set presheaves. Its stagewise fully
faithful completion does not by itself prove that the hom presheaves are
sheaves. A smooth sheaf specialization must establish the actual prestack
hypothesis before using the pointwise fully faithful original-site unit. If
one instead feeds an arbitrary presheaf into composite stackification, its
homwise correction has only the stated local-bijection guarantee. This follows
from the different contracts of `originalHomMap` and `unitFullyFaithful` above;
no claim that the two units preserve arbitrary raw arrows identically is valid.

### Proposed commission brief, using existing owners

### 1. Deliver #746, then the exact #747 comparison

The existing [#746](https://github.com/VladimirMarko/conaled/issues/746) and
[#747](https://github.com/VladimirMarko/conaled/issues/747) contracts already
cover this work. The useful request is to implement them in that dependency
order and export reusable theorem interfaces, rather than create parallel
issues or another quotient representation.

For #746, admit precisely the finite-object, proposition-family, dependent
subtype and truncated-witness fragment used by Myers's finite-subobject
argument. Construct its interpretation in arbitrary smooth slices and prove
substitution. Keep membership and inhabitation undecidable when the source
allows that. An arbitrary proposition embedded in the singleton finite object,
the empty subtype and disconnected changing labels are required controls.

For #747, use `SmoothQuotientSource.model a T`, the actual native groupoid/source
interpretation, and the existing chart-arrow equivalence. The concrete output
should include all of the following:

1. An admitted source identity/fiber family whose interpretation is the actual
   chart-arrow family, with maps in both directions and both inverse laws.
2. Its actual label monomorphism in the slice over every parameter `T`, using
   `act(g,y)=x` and the inverse-label computation above. It must retain the
   whole endpoint equality witness, not decide it or replace it by orbit
   equality.
3. Restriction, identity, composition and inverse comparisons for those maps,
   and agreement with `SmoothActionGroupoid.arrowIso` and
   `SheafGroupoidCompletion.quotient_label`. The noncommuting composition
   calculation above fixes the order expected by the Agda native counterpart.
4. Agreement with the actual original-site regular unit through
   `SheafGroupoid.OriginalSite.comparisonUnit`, using the now delivered
   completion comparison. Derive the needed hom-sheaf/prestack hypotheses for
   the smooth input; do not assume the desired quotient equivalence.
5. Arbitrary quotient torsors treated by a common trivializing cover, with
   transition maps derived from actual torsor arrows and descended using the
   existing effective-descent/recovery interfaces. No global label map or
   global torsor section may be an input.
6. The actual source finiteness conclusion applied to those maps, with the
   four ineffective C4 loops, noncommuting S3 composition, a nontrivial torsor,
   disconnected varying labels and the trivial-group diagonal retained.

This is an exact implementation brief for the existing #747 scope. The
original-site-unit clause is a useful current-API clarification, not a request
to rebuild #732. It should remain an ordinary groupoid comparison unless a
specific consumer requires the separate higher completion programme.

### 2. Deliver the exact model decision in #748

[#748](https://github.com/VladimirMarko/conaled/issues/748) already requests the
correct next theorem: interpret the precise Kock finite-tuple clause, its
internal negation and local existence, using actual scalars and sheaf
exponentials; then prove it from the selected site's ring/cover structure, or
exhibit an exact stage/cover obstruction. Combine it with the existing KL
isomorphism only under proved common model hypotheses.

This matters to the end-to-end bridge because the retained diagonal control
excludes a blanket implication from external classical properness to
unrestricted internal `DPProper`. For a set, the verified source result makes
`DPProper` of its diagonal equivalent to decidable equality. The selected
Kock/KL hypotheses contradict that for the smooth line, while the ordinary
real-line diagonal is a proper classical map. A finite-subobject identity
result is compatible with the control; uniform DP compactness of those
equality fibers is a different claim. These distinctions and the admitted
source fragment are documented in
[myers-properness-comparison.md](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/docs/research/myers-properness-comparison.md).

### 3. Retain the already assigned #722 geometric continuation

[#722](https://github.com/VladimirMarko/conaled/issues/722) owns the ordinary
balanced quotient topology and smooth tensor realization, tensor coherence,
anafunctor transformations/common refinements/composition, qualified
properness transport, and global C4 clutching/no-section, BC4, S3 and
nonreduced tensor consumers. Its fixed-pair native bibundle comparison and
left-principality equivalence are already delivered. A new commission should
ask for the remaining actual tensor/anafunctor comparison under that owner,
without repeating the delivered object/map work or weakening its smooth-cover
and separation hypotheses.

The immutable
[etale-principal-realization.md](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/docs/research/etale-principal-realization.md)
explicitly retains these residuals. It also explains why the cited smooth
instance of Meyer–Zhu's *Groupoids in categories with pretopology* has stronger
Hausdorff assumptions: the primary literature is a structural guide, not a
proof of the current non-Hausdorff smooth realization claim.

The current public orchestration record
[#743](https://github.com/VladimirMarko/conaled/issues/743) says upstream workers
are paused with preserved private work. That is upstream status data. This
assessment sends no instruction to resume them and does not claim access to
or acceptance of their private tensor/coherence candidate.


### The crisp input still to be supplied

The actual source `Orbifolds.CrispIdentityFromFlatPaths.FlatPathEquivalences` is a uniform crisp input at a crisp universe level:

```agda
{@♭ ℓ : Level} → Type (ℓ-suc ℓ)
-- At that level its elements have type:
(@♭ A : Type ℓ) (@♭ x y : A)
  → Flat (x ≡ y) ≃ (box x ≡ box y)
```

`Construction.crisp-identity-induction` already derives the exact `CrispIdentityInduction` record from this independent input `E`, including its propositional reflexivity computation. `CrispFlatPathCoherence` then constructs a coherent comparison, retaining reflexivity, counit and naturality. It does not assert equality with the initially supplied comparison. The missing step is to construct `E` in a model of the actual crisp judgments and demonstrate the source translation and substitution laws; adding `E` as a new assumption does not supply that step. The separate `CrispFlatInduction` and `CrispFlatComputation` also require interpretation.

The equality in these native crisp modules is Cubical **Path**. The finite ordinary source inventory separately contains `Orbifolds.Intensional.Identity.J` for **inductive identity**. Its original reflection failure is cleared by the accepted finite reconstructions; the complete192-source finite semantic consumer now also passes its own native gate. A semantic modal theorem neither fixes compiler reflection nor identifies the two equalities automatically.

### Specific proposed modal-model reference deliverable

[Aagaard–Kristensen–Gratzer–Birkedal, LMCS 20(4):25 (2024)](https://lmcs.episciences.org/14929/pdf), Theorem 3.2, constructs the modal Path-equivalence shape needed by `E`. Theorem 4.10 supplies its model from a cubical MTT cosmos; Theorem 4.15 gives a cubical presheaf construction. These are conditional model-construction results, not an existing interpretation of native Agda `@♭`.

The useful reference deliverable is a particular instance: specify the mode category, the actual modal adjunctions and their units/counits, the selected smooth/formal site and topology, universes at all admitted levels, and the interval/face/coherence data of Definitions 4.5, 4.7 and 4.9. Show that the modal object and introduction map correspond to the modeled source `Flat` and `box`, and derive `E` with substitution. The tiny interval in those definitions is the cubical interval; it is not a claim that all formal Weil neighborhoods are tiny.

[Coquand–Ruch–Sattler (2021)](https://research.chalmers.se/publication/527439/file/527439_Fulltext.pdf), Sections 3.2, 4 and 5.5, provide the sheaf-localization and modal-universe tools. The instance must prove the required small-map hypotheses and that its modal adjunctions descend through localization with the needed coherence. [Shulman v3 (2017)](https://arxiv.org/pdf/1509.07584), Theorem 5.6, gives the exact crisp identity-rule target. Its historical Remark 7.5 must be read together with the later strict-universe theorem below; it does not support a current claim that base univalent higher-topos models are unavailable.

Finally, construct the source/model fundamental preservation theorem for the actually admitted contexts, types, terms and substitutions, including constructor computation and any ordinary-identity/Path comparison used. Retain actual semantic maps and both inverse laws. A Lean reference theorem can guide this work but does not transfer acceptance to Agda, supply the current source captures, or discharge higher quotient/descent comparisons.

The model must serve the explicitly revised fragment. The checked obstruction to the unchanged full native axiom package remains in force; `DPProper`, `Compact.ProperData` and external `IsProperMap` stay distinct. This is a concrete proposal for future reference work, recorded for review only. Nothing has been dispatched.

### A concrete smooth/formal site, and what its models still need

[Schreiber, Differential cohomology in a cohesive infinity-topos, exact author's
version 2016-12-27](https://ncatlab.org/schreiber/files/dcct161227.pdf), §6.5.1,
Definition6.5.5, specifies the full subcategory of opposite smooth algebras on
formal Cartesian stages U×D, with finite-dimensional Weil directions D and
covers Uᵢ×D→U×D that keep D fixed. This includes its actual morphisms; it is
not a claim that the site is a product category. Definitions6.5.7 and
Propositions6.5.8/6.5.11 provide formal smooth higher groupoids, cohesion and
the differential adjoint quadruple. Proposition6.5.10 uses a hypercomplete
presentation, which must be retained when comparing models. This supplies
concrete site and adjunction inputs, without proving this source's entire
scalar or modal signature.

[Wellen, Formalizing Cartan Geometry in Modal Homotopy Type Theory (2017),
official thesis](https://publikationen.bibliothek.kit.edu/1000073164/4287789),
Definition2.3.1, describes formal Cartesian stages and the coreduction
Im(F)(Rⁿ×D)=F(Rⁿ). Section2.2 uses the middle differential functor; Axiom3.4.1
specifies its universe operation, unit, dependent elimination, propositional
computation and identity closure. Chapter4 derives formal disks and formally
etale geometry from that interface. It is a precise modality specification,
not a construction of native Agda crisp semantics or a cubical multimodal
universe. This infinitesimal coreduction is distinct from discrete Flat, and
the inspected sections do not prove the exact internal finite-tuple Kock clause.

### General strict univalent universes already exist

[Shulman, All (infinity,1)-toposes have strict univalent universes,
arXiv:1904.07004v2, 26April2019](https://arxiv.org/abs/1904.07004v2),
Theorems11.1–11.2 andA.26, constructs strict univalent model presentations of
Grothendieck higher toposes. The paper works in classical set theory with
choice and sufficient inaccessible cardinals, using noncumulative Tarski
universes. Its footnote5 leaves syntax/model initiality outside the proof;
Section11 leaves the described HIT universe closure unsettled in that paper.
These are statements about the2019 text's scope, not claims about later work.
The modal extensions discussed in§1.3 and Remark9.7 do not themselves give
this project's native crisp-context interpretation.

For the present bridge this is a base existence route for the chosen compatible
higher Cahiers fragment. The useful task is the particular cubical/modal/crisp
instance and its source adapter, with exact constructor and substitution laws.
It is not a request to invent a general univalent-topos existence theorem.

### Reviewable model-instance brief; not dispatched

Use the preceding references to deliver four connected constructions:

1. Fix the actual smooth/formal site, coverage, size bounds and sheaf versus
   hypercomplete convention, and the required adjunctions in slices.
2. Present its cubical operations and admitted universes, then prove the actual
   modal functors meet the cubical-MTT and sheaf-localization hypotheses.
3. Interpret the crisp contexts and construct the exact E above with source
   substitution; use the existing crisp-identity adapter only afterward.
4. Prove the represented scalar and selected finite-Weil clauses internally,
   or exhibit the precise failed clause. Retain #748's finite-tuple obligation,
   then supply #746's finite-subobject/slice argument and #747's actual quotient
   identity comparison with both inverse maps and all-parameter descent.

These tasks must identify the authorized compatible fragment explicitly. The
checked conditional incompatibility of the unchanged joint package remains.
No issue, comment, message, assignment or commission has been sent.

### Useful current conaled work and its exact boundary

The current [native finite coherence report](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/docs/research/native-finite-coherence.md)
and both actual `NativeStructureFiniteCoherence` implementations contain
native whole-path composition, whiskering, selected associators, unitors,
triangle/pentagon comparisons and substitution comparison cells. The actual
`compareCells` signature requires native sethood of the target decoded
carrier. Its implementation calls `wholeThreePath`. Both `triangle` and
`pentagon` use that comparison on two already constructed cells. Therefore
these results cannot be used to fill our missing chosen-path square by
assuming our independent term or factorization space is a set. The report
explicitly excludes non-set carriers and a further cell comparing the
substitution comparisons.

This nonetheless provides two useful techniques. First,
[`NativePathWhiskering`](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/SquareKit/Internal/Cubical/NativePathWhiskering.lean)
constructs concatenation as a family morphism using the generic element,
lambda and actual reindexing isomorphisms. `rightMap_apply` and
`leftMap_apply` compute its action on complete terms; applying these maps
to native cells gives actual whiskering. A map on global sections alone
would miss this substitution content. The Cartesian implementation repeats
the construction with its own filling operations.

Second, the finite coherence implementation gives `selected` an opaque
shared boundary together with `selected_eq : selected e = Coded.path e`.
`selected_carrier` retains the actual `ua` of the same full map/witness pair.
Explicit result types and this shared boundary were the stated solution
to conversion-budget failures. This is a useful design precedent for our
explicit equation-transport repair, not evidence that the Agda repair will
check faster. The actual mathematical object and recovery theorem remain
available; no checking flag or definitional computation is silently assumed.

The [finite higher completion report](https://github.com/VladimirMarko/conaled/blob/f2ff5bece27786523d97863f225f0100f594c804/docs/research/finite-higher-completion.md)
has a substantially stronger external mapping interface than a set quotient:
weak maps, transformations, modifications, actual completion unit, both
recoveries and a mapping biequivalence. Its admitted site is still the opens
of the discrete two-point space. The normalization has no composable triple
of nonidentity restrictions. Its implemented completion/mapping theorem
currently uses `FullDiagram.{0,0,0}`. The report itself retains general-site
overlap/refinement, unnormalized tricategorical representation, original-site
groupoid comparison, untruncated sheafification and hypercompletion as
separate open contracts. Thus it is useful comparison material for our
effectivity/descent branch but cannot discharge that branch as it stands.

### Proposed non-set pasting brief; not dispatched

**Construct non-set native dependent path pasting in both cubical models.**
Use arbitrary lawful fibrant families, without a carrier-set premise. Start
from the existing selected concatenation and native whiskering. Construct
the dependent associator over the actual chosen base associator and prove
its four boundary computations. Construct the image square for mapping
a dependent composite, retaining the exact congruence-composition base cell.
Prove the substitution comparison at generalized elements, retaining the
original and substituted fillers rather than comparing only vertices.

The first acceptance client should recreate the precise four-cell pattern
now implemented in Myers: prefix a supplied dependent source square,
apply the actual dependent associator, suffix a supplied naturality square,
and invert the actual associator. Export its whole square and its full
mapped-image comparison relative to the four faces. It should work on an
admitted non-set carrier and include a nontrivial second-path control.
No desired final square, setness assumption, common-host equality or
identity of independently supplied fillers may be an input. This is a
missing extension of the currently inspected #701 result, not a request
to redo its existing finite set-carrier coherence.

This commission would improve the reusable native model layer. It would
still need an explicit Agda translation and source-model interpretation;
it cannot certify the current Myers source by citation.

### Proposed overlap extension under existing #721; not dispatched

Extend the current finite completion from the two-point site to a finite
cover with nonempty pairwise and triple overlaps and a nonidentity
restriction chain of length three. A clear test is the discrete four-point
space with cover `{1,2,3}`, `{1,2,4}`, `{1,3,4}`: its triple intersection is
`{1}`, and its open poset forces longer restriction chains. Specify all
overlap comparison cells and their coherence before completion.

Require the actual unit, all-cover descent and the mapping biequivalence
on maps, transformations and modifications, with both literal recoveries.
Include a weak-map compositor control and a nonidentity modification that
survives and is recovered. This isolates genuinely new overlap/coherence
work missing from the currently inspected two-point theorem. General
small-site completion and hyperdescent remain later theorems.

### Primary literature that changes implementation choices

1. **Lumsdaine–Warren, The local universes model (2015).**
   [Versioned full text](https://arxiv.org/html/1411.1736v2), especially
   §3.1–3.4 and the identity eliminator construction. It starts with an
   actual comprehension category, suitable products/exponentials and weakly
   stable constructor structure, then constructs a split model with strict
   substitution. The useful route for the ordinary branch is to interpret
   each constructor over a generic parameter object and reindex it.
   Our finite denotation alone does not provide those global hypotheses,
   and local-universe strictification does not by itself construct the
   desired internal univalent universe or smooth/modal structure.

2. **Cohen–Coquand–Huber–Mörtberg, Cubical Type Theory (2016/2018).**
   [Versioned full text](https://arxiv.org/html/1611.02108v1), §§4–8 and
   Appendix B. Composition, filling, Glue, the universe and the syntax
   interpretation are separate constructions. This supports keeping our
   exact filling and source soundness obligations explicit: host Cubical
   Agda paths alone do not constitute a constructed universe interpretation.

3. **Orton–Pitts, Axioms for Modelling Cubical Type Theory in a Topos
   (2018).** [Journal article](https://lmcs.episciences.org/5028),
   [versioned preprint](https://arxiv.org/abs/1712.04864v4).
   Its internal-topos treatment specifies interval/cofibration and uniform
   filling requirements. It is a useful checklist when choosing a sheaf
   or presheaf model; ordinary sheaf structure does not automatically supply
   these ingredients.

4. **Angiuli–Brunerie–Coquand–Harper–Hou (Favonia)–Licata, Syntax and
   models of Cartesian cubical type theory (2021 volume; online 2022).**
   [Author PDF](https://www.cs.cmu.edu/~rwh/papers/uniform/uniform.pdf),
   [journal record](https://doi.org/10.1017/S0960129521000347).
   It gives a constructive Cartesian cubical model and mechanized Kan
   closure for its type constructors and univalent universe. Its cube
   category has diagonals but no primitive connections or reversal, so
   the Cartesian and De Morgan filling algorithms should not be identified
   by renaming. This is the direct primary comparison for the two conaled
   native implementations.


The fresh [#721](https://github.com/VladimirMarko/conaled/issues/721) body
explicitly retains nontrivial overlaps/refinements and general small sites.
[#744](https://github.com/VladimirMarko/conaled/issues/744) owns unnormalized
coherent-diagram recovery on the present finite site, and
[#745](https://github.com/VladimirMarko/conaled/issues/745) owns groupoid
specialization with actual units and full mapping comparison. The overlap
proposal belongs under those existing owners; it is not a duplicate request
for the already delivered ordinary original-site #732 result.

### Further primary references for explicit higher pasting

[Kraus–von Raumer, A rewriting coherence theorem with applications in homotopy
type theory, published online 2023](https://doi.org/10.1017/S0960129523000026),
Theorem30, constructs a homotopy basis for a terminating type-theoretic
2-polygraph with congruence closure, inverse cancellation, a
Winkler–Buchberger structure, and cancellation of empty closed zig-zags.
The last condition matters for non-set objects; it is not automatic merely
from endpoints. Section4 has an Agda formalization targeting2.6.2.2. The
quotient-elimination applications in Section5 retain1-type restrictions.
Thus the construction is a useful method for organizing explicit higher
coherence, not a theorem making all parallel paths equal.

[Mimram–Oleon, Coherent Tietze Transformations of1-Polygraphs in Homotopy Type
Theory, FSCD2025](https://doi.org/10.4230/LIPIcs.FSCD.2025.30), Proposition25
constructs functorial equivalences from Tietze transformations; Theorem28
transfers a coherence structure along the specified0-dimensional presentation
change. Its1-polygraphs can have type-valued generators, but its transfer
theorem has this particular dimensional scope and an explicit coherence
premise. Much is formalized in Cubical Agda. The paper treats higher-dimensional
transfer as further work, so it does not supply this project's complete
dependent higher square or arbitrary higher descent.

The project-specific inference is a focused reference brief: present the actual
finite path expressions and selected coherence cells as a typed rewriting
problem; prove the needed local confluence and empty-loop cases; preserve every
chosen filler through the interpretation; and prove reindexing/substitution and
both presentation-recovery laws. The current based-path certificate proofs may
supply some of those ingredients. Their suitability still requires an explicit
construction. Neither theorem licenses replacing the current non-set semantic
path spaces by sets or discarding the outer comparison residual. This could
strengthen the already drafted non-set pasting brief under existing capability
owners; it has not been sent or assigned.


### Further primary references for the exact quotient and geometric maps

[Ahrens–Kapulkin–Shulman, Univalent categories and the Rezk completion](https://arxiv.org/abs/1303.0584)
gives the categorical identity/isomorphism completion architecture. It guides
the actual full-faithful map and its inverses, without proving the smooth
source interpretation or predicting native checker cost.

[Stacks Project, tag04UV](https://stacks.math.columbia.edu/tag/04UV)
constructs action quotient stacks via torsors and computes the local arrow
sheaf. Its right-translation inverse-label convention is the relevant proof
pattern for the exact coordinate alignment above. This algebraic reference
is not a smooth-site comparison theorem.

[Lerman, Orbifolds as stacks](https://arxiv.org/abs/0806.4160) and
[Meyer–Zhu, Groupoids in categories with pretopology](https://tac.mta.ca/tac/volumes/30/55/30-55abs.html)
provide the groupoid/bibundle/stack comparison framework. The actual selected
site, cover, representability and separation hypotheses must be established.
In particular, stronger Hausdorff assumptions of a cited smooth instance do
not prove the current non-Hausdorff native realization. Neither reference
identifies unrestricted internal DPProper with classical properness.

### Reading and trust scope

Root and independent reviewers examined the exact relevant declarations and
research notes for original-site completion, native principal/bibundle
recovery, chart labels, finite native coherence and finite higher completion.
Primary papers were consulted for strictification, cubical models, crisp
identity and sheaf universes. The source-level findings above distinguish
proved reference interfaces from the joins still missing locally. Source
reading, reviewed draft briefs and exact Git-byte verification are the scope
of this refresh. No new upstream work was commissioned or accepted here.

## 3. Additional requirements retained from the earlier briefs

These conditions remain part of the request even though they appeared outside the latest assessment section. They qualify the work packages above; they do not revive superseded commissions.

### 3.1 End-to-end theorem ownership and exact properness scope

Keep [#724](https://github.com/VladimirMarko/conaled/issues/724) as the end-to-end source/model/properness owner for the work split into #746, #747 and #748. The eventual comparison must name an exact Myers source theorem, its admitted interpretation, all original quantifiers and modal/crisp restrictions, and the direction actually transported.

The following distinctions are mandatory:

- Internal `DPProper`, the explicitly named Agda predicate `Compact.ProperData`, and external Mathlib `IsProperMap` remain separate until a theorem relates specified interpretations under specified hypotheses.
- The compact-fiber implication must retain its set-codomain condition where that condition belongs to the source statement. A finite-subobject result is not automatically a uniform compactness theorem for all equality fibers.
- The full infinitesimal neighborhood `𝔇` and a first-order infinitesimal object `D` are not interchangeable. The comparison must say which object the source theorem quantifies over.
- The external finite-group proper-étale theorem retains its finite-group and separation/countability hypotheses. A more general smooth action core for arbitrary discrete groups does not remove those hypotheses from that separate properness theorem.
- The actual interpreted source term and its identity/fiber map must be compared with the external construction. A target transport equality, a common endpoint, an object-level bijection or an externally assigned final quotient alone is insufficient.

The retained real-line diagonal control and the exact conditional joint-package incompatibility are constraints on the requested statement. They must not be omitted to make the comparison appear stronger. The positive route must specify the compatible fragment and prove its retained model hypotheses.

### 3.2 Actual source admission, dependent structures and universe levels

The delivered native structure-identity machinery is useful within its admitted grammar. It does not automatically admit every source record needed by this project.

For any selected `BranchChart` or comparable dependent source consumer, construct the actual context and dependent family, not merely a host record with a similar name. Retain the varying domain `Fin n → X → U`, a target depending on the domain witness, internal domain propositionhood and the whole hom-equivalence. A fixed host `Prop` is not an internal universe of proposition families.

The inspected recursive structure grammar contains `carrier`, `fixed`, `product` and `function`; genuinely dependent structure-field binders, native universe-code elimination and unrestricted law universes require their own admission/interpretation when the consumer needs them. The lower `UaStructured.equivalence` theorem can be reused after the required lawful dependent family and field-preservation path are actually constructed.

Keep the original code and truth levels. In the retained ordinary bounded-truncation source, `Code ℓ = lsuc ℓ` and `Truth ℓ = lsuc (lsuc ℓ)`; at real-site level 2 these are levels 3 and 4. A set-valued closed-sieve proposition code and a groupoidal slice-code context cannot be identified merely because decoded witnesses compare. Do not introduce resizing or silently lower a universe.

Ordinary inductive identity/J and native Cubical Path need an explicit interpretation comparison and its computation/substitution laws whenever both participate in the source adapter. The now accepted finite gap-base interpretation does not by itself supply that comparison for all source programs.

### 3.3 Constructive gluing and the selected-operation boundary

Existing Lean connectors that use `noncomputable` definitions or `.choose` may be legitimate in their explicitly classical external setting. They do not, by themselves, supply constructive Agda connector or gluing data. A constructive port must retain the actual principality data, supplied sheaf structure, local isomorphisms and certificates, maps in both directions, both inverse laws, arbitrary compatible arrows, and matching/glue behavior.

For dependent constructor comparisons, retain the actual decoded-family maps, selected lawful filling operations and their whole recovery equations. A supplied small presentation and chosen filler cannot be replaced by an assertion that some comparison exists. The native and Cartesian models must use their own actual filling algorithms, including the Cartesian variable-cap and graph-cap data where present.

Equality of fixed independently rebuilt bodies, a native path comparing bodies, and existence of an isomorphism between decoded families are different strengths. State which one the consumer needs and proves. Existing exact selected-body recovery and fixed-constructor recomputation should be reused; they do not imply uniqueness of arbitrary fillers or arbitrary cross-model selected paths.

### 3.4 Sheafification and the empty-stage controls

Retain the delivered sheafified-decoder result and the [#654](https://github.com/VladimirMarko/conaled/issues/654) exact-recovery obstruction as model constraints. Arbitrary exact recovery of raw constant fibers is not a valid unrestricted requirement: the empty-open case already obstructs it. State the corrected/sheafified object, its actual unit and the precise recovery hypothesis.

Likewise, stagewise fully faithful completion of an arbitrary presheaf groupoid does not prove that its hom presheaves are sheaves. A raw unit, a homwise corrected unit and the fully faithful unit for a genuine prestack have different contracts. Preserve the empty cover, genuinely joint covers, locally varying labels, new arrows introduced by sheafification, and all-map recovery when those cases belong to the selected theorem.

### 3.5 Controls that every relevant package must retain

| Area | Required control or boundary |
| --- | --- |
| Finite subobjects | An arbitrary proposition as a subobject of a singleton; empty subtype; disconnected parameters with changing labels; no silent decidability or choice of a truncated witness. |
| Quotient identities | Four distinct ineffective `C4` isotropy loops; noncommuting `S3` composition; the actual inverse-label orientation; full endpoint equality witnesses. |
| Torsors and descent | A nontrivial torsor without a global section; actual common trivializing covers and transition maps; both descent/recovery directions. |
| Properness | The trivial-group diagonal and smooth real-line diagonal controls; exact internal predicate and external direction; all source hypotheses retained. |
| Smooth tensor and anafunctors | Global `C4` clutching/no-section, `BC4`, `S3`, and the specified nonreduced tensor consumers; actual smooth-cover and separation hypotheses. |
| Higher pasting | An admitted non-set carrier with a nontrivial second path; the chosen associators, four faces, original/substituted fillers, outer residuals and both recovery laws. |
| Finite higher completion | Nonempty pairwise and triple overlaps, a length-three nonidentity restriction chain, a weak-map compositor, and a nonidentity modification that survives and is recovered. |
| Sheaf/model recovery | Empty-stage behavior and a genuine joint-cover example; no global chart/label selection added as a premise. |
| Native source semantics | Actual contexts/types/terms/substitutions and constructor computations, explicit code/truth levels, and each ordinary-identity/Path comparison that is used. |

## 4. Consumer-selected interfaces to reconcile before commissioning

The following requirements are retained from older assessment sections. Their issue-state observations were not newly reconciled by this export. They should be checked against subsequent repository delivery before assigning any work. They are not blanket prerequisites for using an already delivered fragment.

| Existing owner | Retained consumer requirement | Selection condition |
| --- | --- | --- |
| [#621](https://github.com/VladimirMarko/conaled/issues/621) | Concrete nonidentity lattice transport, the dependent order witness and comparison with the independently defined direct route | A lattice/order consumer requiring that actual nonidentity transport. |
| [#680](https://github.com/VladimirMarko/conaled/issues/680) | Extend the law grammar and its interpretation/recovery across the required universes | A source structure whose actual law levels exceed the delivered finite grammar. |
| [#687](https://github.com/VladimirMarko/conaled/issues/687) | Independently define structured homotopy-equivalence composition and inversion; compare the whole selected-`ua` paths while retaining the selected witnesses and substitution at the stated homotopy level | A whole-path operation comparison beyond the existing fixed presented-model result. |
| [#688](https://github.com/VladimirMarko/conaled/issues/688) | Cross-model comparison beyond constant presented families, with actual code, decoder and equivalence comparisons and whole recovery compatibility | A concrete native-versus-Cartesian consumer that needs those independently selected structures. |
| [#676](https://github.com/VladimirMarko/conaled/issues/676) | General discrete nonfree associated-space construction with the required actual comparison | A selected nonfree associated-space consumer. |
| [#677](https://github.com/VladimirMarko/conaled/issues/677) | A selected positive-dimensional associated-bundle consumer with its actual product charts, geometric data and comparison maps | A selected positive-dimensional instance; the base/fiber model and hypotheses must be fixed first. |

A generic adapter from independently supplied ordinary smooth groupoid maps to the represented sheaf `Operations`/`Laws` may be needed if the chosen source theorem uses arbitrary presentations. First compare that precise consumer with the current native realization and bibundle APIs. The earlier bounded absence observation is not a current proof that the repository lacks such an adapter.

## 5. Delivered work to reuse, with its boundaries intact

These older requests should not be recommissioned merely because they still appear in historical notes. Reuse their actual published interfaces and check the hypotheses of the selected consumer.

| Delivered area or owner | Reuse requirement and retained limit |
| --- | --- |
| [#717](https://github.com/VladimirMarko/conaled/issues/717): proper-anchor branches | Reuse the actual finite local branches, complete arrows, endpoint certificates, rectangle restrictions and sheaf descent. Preserve the theorem's geometry and separation hypotheses. The prior preference not to edit #717 remains in force. |
| [#719](https://github.com/VladimirMarko/conaled/issues/719)/[#720](https://github.com/VladimirMarko/conaled/issues/720): operations and branch-choice comparison | Reuse the independently supplied operations, complete witnesses and branch-choice comparisons. These do not replace the admitted source interpretation. |
| [#727](https://github.com/VladimirMarko/conaled/issues/727): principal-bundle completion | Reuse actual completion maps, regular-bundle data and full mapping-category interfaces in their specified site. |
| [#728](https://github.com/VladimirMarko/conaled/issues/728): covering-atlas equivalence | Reuse the general actual completed-map equivalence and its recovery scope rather than revive the older pre-delivery request. |
| [#732](https://github.com/VladimirMarko/conaled/issues/732): original-site stackification | Reuse the actual unit, arbitrary-cover ordinary descent, full categories of transformations/modifications, and represented-principal-bundle comparison. This is not unrestricted higher completion or hyperdescent. |
| [#667](https://github.com/VladimirMarko/conaled/issues/667): display descent | Reuse the constructed display/descent interface under its actual hypotheses; preserve all-map and recovery data. |
| [#625](https://github.com/VladimirMarko/conaled/issues/625): native structure identity | Reuse the admitted grammar and its native recovery. New dependent fields and code elimination still require actual admission. |
| [#631](https://github.com/VladimirMarko/conaled/issues/631)/[#671](https://github.com/VladimirMarko/conaled/issues/671): fixed constructor-body recomputation | Reuse the proved fixed-body equations in both models, retaining their actual fillers, parameters and substitution conditions. |
| [#701](https://github.com/VladimirMarko/conaled/issues/701): finite native coherence | Reuse chosen operations and finite set-carrier coherence; the new non-set dependent-pasting brief must not assume its target-set premise. |
| Fixed-pair part of [#722](https://github.com/VladimirMarko/conaled/issues/722) | Reuse the native/sheaf bibundle object and all-map comparison, inverse maps, triangle equations and principality equivalence. The remaining tensor/anafunctor continuation is separate. |
| Present finite part of [#721](https://github.com/VladimirMarko/conaled/issues/721) | Reuse the discrete two-point completion with its actual unit and mapping biequivalence. New overlaps, longer chains, unnormalized recovery and larger-site/hyperdescent claims retain their distinct contracts. |

The constructive/source requirements in Section 3 continue to apply when using these results. A closed issue or an upstream completion report alone is not a local Agda proof or a fresh replay of the upstream build.

## 6. Required delivery package for any future commission

### 6.1 Scope and provenance

1. Reconcile the proposed work with the existing owner and delivered interfaces. Reuse the existing issue where it owns the exact work. Do not create a parallel issue or edit #717 unilaterally.
2. Resolve then-current `master` immediately before commissioning and again when implementation starts. The reviewed pin in this document is not permission to begin later from an obsolete base.
3. Record the actual base commit, candidate commit, Lean/toolchain and Mathlib identities, selected scope and all environmental assumptions. Preserve the actual source files needed to inspect the claim.
4. Give an exact statement-to-source table: source theorem or judgment, admitted fragment, semantic interpretation, target theorem, hypotheses, universe levels and the direction of each comparison.

### 6.2 Mathematical content

Provide the actual definitions and theorem interfaces, including the maps and their computation equations. Whenever an equivalence is claimed, include both inverse laws and the relevant units/counits or triangle equations. Include restriction/substitution/naturality, arbitrary compatible arrows, and the chosen higher cells at the level claimed.

For a new source fragment, give its contexts, types, terms, substitutions and constructor preservation. For a new model, construct the needed interpretation data and verify the advertised hypotheses. For a negative model decision, identify the exact failed clause, stage, cover or counterexample and its scope.

No desired final equivalence, identity-family comparison, coherence square or source soundness theorem may simply be an input field. No missing proof may be replaced by `sorry`, an unexamined extra axiom, set truncation, resizing, global choice of a torsor section or equality of independent fillers. Classical principles used by an external Lean branch must be stated and audited; they do not silently become premises of the constructive Agda branch.

### 6.3 Validation and review

Deliver reproducible checked examples for the relevant controls in Section 3.5, together with actual build commands and outcomes. Include transitive axiom/dependency evidence for the exported theorems and an independent review of the complete statements, constructions, assumptions and counterexamples. Attribute any upstream build report precisely; distinguish it from a locally repeated build.

Report failures and bounded results honestly. A result over a normalized two-point site, a set target, a fixed source grammar, a single cover or an explicitly classical model must retain that scope in the final API and report. A completed small leaf does not certify its pending full consumer.

### 6.4 Acceptance on the Myers side

The reference deliverable must be usable to build the explicit local comparison. Its existence does not transfer Lean acceptance to Agda. Local acceptance still requires the actual source adapter, relevant model hypotheses, exact maps and recovery laws, and the complete native consumer under the pinned checking rules.

The finite 192-source gap-base interpretation now supplies one real local milestone. The general source fundamental theorem, concrete modal/crisp and universe model, remaining native kernel-pair proof, higher coherence and full external orbifold bridge remain separate obligations. Reference work should identify exactly which of those obligations it discharges and what remains.

## 7. Commission and communication record

- **New commissions dispatched in this session:** none.
- **GitHub issues created:** none.
- **Existing issues/comments/assignments/branches edited:** none.
- **Upstream messages sent or pause lifted:** none.
- **Reference pin refreshed:** yes, to the immutable commit stated at the beginning, with the 351 selected files verified.
- **This document:** a standalone requirements export requested by the user, prepared for upload through `create_library_file`.

Any future dispatch should be reported to the user with its exact owner, agreed scope, actual reference/base identity and status. The current instruction not to unilaterally create an issue in the `conaled` repository remains applicable.


## Export provenance

This standalone file was consolidated from the current handoff and its retained requirement scopes on5December2026. The current handoff bytes used for the export have SHA256 `0cb7b29432c6ba4f601f2a6073f491754d6b93bcb0bdd862b9a65c5b9f113377`. Local archive and document upload identities are reported with the actual successful upload responses; no future publication identity is invented in this file.
