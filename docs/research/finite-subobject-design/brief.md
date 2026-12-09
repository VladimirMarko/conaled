# Decision: constructive finite-subobject source admission (#746)

User authorized working through all #806 requirements on 2026-12-09 until fulfillment or weekly limit, with full completion/publication and related-issue reconciliation after each delivery. Preserve mathematical quality. This assessment is required by #746 before consequential source/model architecture changes. Current clean base: 251b0bab138f55e8d93d2afdf01f23d4bcccf393. Work in current checkout; assessors read only, may use isolated scratch probes; do not change repository, tracker or other sessions.

## Required capability

Admit the exact finite-object, arbitrary proposition-family, dependent subtype and truncated-witness argument used by Myers 2205.15887v1 Definitions 6.1.1, 6.1.3 and Lemma 6.1.5. Subfinite means embedding into some finite ordinal; subfinitely enumerable means a surjective image of a subfinite set; properly finite means subfinitely enumerable plus decidable equality. Membership and inhabitation remain undecidable in the source. Construct actual interpretation and substitution in arbitrary smooth sheaf slices, with singleton arbitrary proposition, empty subtype, disconnected varying labels. No mere host Lean theorem named internal or final soundness field. No new axioms/resizing/selected truncated witness/global torsor section. Existing ordinary/source clients retain their assumptions.

The paper is https://arxiv.org/html/2205.15887v1, section 6.1. Root inspected the exact definitions and lemma. Proposition 6.1.7's printed uniqueness orientation is separately corrected in repository research; do not use it silently. The retained reference request is docs/history/myers/conaled-requirements-2026-12-05.md; current technical contract is issue #746 (root can provide fetched text). #747 then requires actual quotient identities via chart labels and descent. #748 has separate scalar/Kock semantics; avoid a universal framework demanded by neither consumer.

## Existing evidence and candidate routes to assess

- SquareKit/Internal/Logic.lean: explicit regular many-sorted syntax and derivations with equality/atoms/conjunction/existential; no bottom/disjunction/universal/negation. SheafFormula/SheafSoundness use closed Subfunctor predicates and localImage; SheafContexts proves actual substitution and Beck-Chevalley.
- Internal/DependentJudgments has Contextual, Sigma and GuardedTheory syntax/models; source judgments and model rule soundness are separate. Determine actual reusable slice models before assuming a native record admits source syntax.
- SmoothQuotientSource.model supplies a different typed path/J fragment over the torsor quotient; it does not already admit arbitrary predicates/finite objects/subtypes. Reuse where compatible, without replacing its APIs.
- Existing SheafImage/SheafBaseChange, sheaf slice/function, locally constant sheaf/label APIs should supply semantic mechanisms. SmoothLocallyConstantGroup and SmoothOpenSite namespace locations lead to actual finite objects, with variable sections on disconnected stages.
- Candidate A: extend existing regular source syntax with the small extra connective/judgment support needed; derive finite-subtype theorem in this source and interpret it through closed predicates and slice displays.
- Candidate B: use guarded dependent judgment schemas for a bounded finite-subobject fragment, interpreting contexts/types/substitutions and primitive finite/proposition/subtype/truncation rules through existing sheaf displays; derive the target theorem, never assume it.
- Candidate C: another smaller reusable encoding grounded in existing facilities, provided it really admits the source constructors/proof and proves their interpretation rather than rebranding external semantic data.

No route is adopted yet. Assess which yields honest source admission and maintainable interfaces. In particular, natural internal decidability is not stagewise Classical.decEq on sections; witnesses/truncated existence must be local and substitution-stable. Finite locally constant labels are not a cardinal bound on all section sets. A general subobject of a finite sheaf is not locally constant merely by being a subobject.

## Independent lenses

1. Contract/foundations: exact constructive derivation and sheaf truth semantics, quantifiers/truncation, discriminating controls; prove or refute key assumptions on paper, identify minimal semantic obligations.
2. Implementation/use: inspect current declarations and actual constructors; propose concrete module seams, reusable APIs and manageable implementation order; check builder/caller burdens and existing clients.
3. Alternatives/generality: compare routes and alternative categorical/source presentations, identify unjustified assumptions, propose smallest sound route and a discriminating probe; distinguish encoding limitations from mathematics.

Each assessor inspects primary evidence, saves report in its assigned path in docs/research/finite-subobject-design/, and returns recommendation/evidence/concerns/smallest correction/tests/limits. Do not read other reports or coordinate conclusions until all initial reports are saved. No recursive design-challenge or delegated agents. No approvals of implementation are claimed by this assessment.
