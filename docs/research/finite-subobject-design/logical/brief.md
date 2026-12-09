# Logical source rules for the finite-subobject proof

## Decision and requirements

Choose the remaining logical/source representation needed to fulfill #746, preserving library quality and existing clients. The full acceptance contract is [#746](https://github.com/VladimirMarko/conaled/issues/746). The original request pin is f2ff5bece27786523d97863f225f0100f594c804; current published HEAD c6adfe0f5d15fa68f894e9c4d28dba300e2a47f4 delivered semantic groundwork #813. The full source finite-subobject result remains open. User authorizes implementing the whole Myers request and updating affected issues on completion. No host-specific paths in published records. This is a read-only design assessment, not acceptance review.

The accepted mathematical target is Myers 2205.15887v1 Lemma 6.1.5 using the original subfinite, subfinitely enumerable and properly finite definitions. Candidate bounded witness normal form:
SpanCode A = Sigma n:Nat, Sigma P:Pred(Fin n), Surjection (Sigma i:Fin n, Holds P i) A.
Its equivalence to arbitrary-domain subfinite spans needs a source derivation. Given embedding e:Y→Fin n, collect P(i)=exists y,e(y)=i, prove the fiber of e is a proposition from injectivity, eliminate its local truncation back into that fiber, and descend a surjection Y→A. Do not make this normalization or the final finiteness conclusion a primitive rule/model field. Arbitrary predicates must not acquire decidable membership or inhabitation, and truncated witnesses cannot be chosen globally. A source proof of equality between subtype inhabitants should preserve the parameter and endpoint equality predicate. Required controls include arbitrary proposition subtype of a singleton, empty subtype, disconnected changing labels, and arbitrary smooth parameters/substitutions. Preserve the DP obstruction.

## Actual uncommitted implementation to inspect

Current checkout has unreviewed/unpublished #746 modules; freeze these inputs during assessment. Main agent will not edit them until initial reports return. They compile in focused builds, not yet exact-candidate integrated acceptance.

- SquareKit/SplitSheafProposition.lean: closed predicates as proof families, identity predicate/type and strict substitution.
- SquareKit/Internal/DependentJudgments/SheafStructural.lean and SheafModel.lean: actual split-sheaf structural model and contextual J via reflexive-root/telescope isomorphisms. Reuses existing source Contextual/Sigma.
- SquareKit/SplitSheafSigma.lean and Internal/DependentJudgments/SheafSigma.lean: dependent sums via totalDiagram reassociation; strict substitution, existing Sigma capability and Stable instance.
- Internal/DependentJudgments/Pi/{Capability,Syntax,Operations,Theory}.lean and SheafPi.lean: source Pi/lam/unlam, computation, generic soundness, exact reduct, actual sheaf instance. Semantic pi/lam substitution checks retained.
- SquareKit/SplitSheafTruncation.lean: local-image truncation, introduction, eliminator into arbitrary fiberwise subsingleton target, beta, context naturality, propositionTruncIso. Internal/DependentJudgments/Truncation/* and SheafTruncation.lean admit guarded source truncation. Proposition is a source judgment; the model checks fiberwise subsingletons. Source rules currently establish it for truncations, with arbitrary proposition assumptions allowed. They do not yet derive it for equality/Pi/embedding fibers.
- SquareKit/SplitSheafPredicateCode.lean: collectType A B classifies local inhabitation of any dependent family B over Γ.A; holdsType A (collectType A B) = trunc B; actual code substitution and proposition recovery iso. Internal/DependentJudgments/PredicateCode/* and SheafPredicateCode.lean admit corresponding raw source code formation, collection, decoding, proposition and collection-beta rules. This uses the actual classifier, not a host-predicate payload in source syntax.
- Examples/SheafComprehensionSource.lean: source beta derivations for Pi/truncation/collection, arbitrary proposition parameters, explicit smooth source model and universe checks. SquareApplications imports it.
- Existing semantic helpers: SheafPredicate, SheafQuantifier, SheafDecidableEquality, SmoothFiniteObject, SheafTruncation, SheafPredicateCode. Existing source authoring/equality machinery: Internal/DependentJudgments/{Authoring,DependentAction*,Sigma/*}.

Important correction: smooth Site and arrows are Type 0; its actual classifier has Type 0 sections. Earlier published prose incorrectly said Type 1. Current docs and issues #746/#813 record the correction; source code was already correct. Generic Pi/code models use section universe max u v. Universe lifting preserves/refects predicates and local images on a lifted object; it is not resizing or a full universe interpreter.

## Open alternatives, not requirements

One route adds logical constructor capabilities over proposition families to the current contextual source: local bottom and join, implication/quantification as needed, and rules deriving the proposition judgment for equality, Pi and embedding fibers. Join can classify local inhabitation of either family; elimination into a proved proposition is valid. Existing Pi/Sigma/Id may derive some logical constructors and laws rather than requiring new fields. Another route uses a separate explicit formula layer interpreted by closed predicates, linked to proof families and existing source terms. Assess whether this duplicates machinery or simplifies final proof authorship. Do not choose a route merely because adapters already exist.

Finite-specific primitive rules should be bounded: actual natural-bound and finite-family formation and its internal equality decision, zero and singleton controls. The final inheritance/normalization results must be derived. Identify the smallest exact constructor/rule set and a realistic authored source proof path, including substitutions and the universe/finite-display comparison. Avoid indefinite expansion into unrelated general foundations.

## Perspectives and reports

1. Foundations: what rules are actually needed; derive rather than assume isProp of embedding fibers; what obligations are missing for normalization and final finiteness?
2. Implementation/use: inspect existing source APIs, concrete exact source expression/derivation route, avoid parser/transport boilerplate that defeats proof authors. Where can source capabilities/laws be reused?
3. Alternatives/generality: compare logical-constructor and formula-layer designs, expose unnecessary assumptions or mismatched semantics, propose discriminating checked specializations.

Each writes its own report in this folder: foundations.md, implementation.md, alternatives.md. Do not read other assessors' drafts or coordinate conclusions. Do not read the prior individual design reports; the shared requirements and current implementations are the evidence for this assessment. Read relevant repository guidance before work. You may run small isolated scratch Lean experiments under your own subdirectory with `direnv exec . lake env lean ...`; do not modify repository files, create issues, spawn agents, or contact other sessions. Report executed checks separately from proposed proofs. Return concrete recommendations, strongest retaining evidence, supported concerns, smallest corrections, missing evidence and exposure limits. Three fresh same-approved-configuration agents are independent inquiries, not model diversity.
