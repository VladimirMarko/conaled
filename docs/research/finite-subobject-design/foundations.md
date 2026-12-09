# Contract and foundations assessment for #746

Assessment base: `251b0bab138f55e8d93d2afdf01f23d4bcccf393`, verified with `git rev-parse HEAD`. This is an independent initial report. I read the shared brief and repository guidance, inspected the declarations below, and checked the cited paper online. I did not read another assessor's report, change the repository, or execute Lean probes. Mathematical constructions proposed below are paper arguments, not checked new Lean results.

## Recommendation

Retain the existing closed-predicate/local-image semantics and build a bounded dependent source fragment over actual sheaf displays. The guarded presentation is a plausible source host because it separates raw expressions, admitted judgments and interpretation. It does not yet supply the required sheaf model. Before committing to that route, implement the discriminating proposition-subtype and local-truncation probe described below. Extending the regular calculus is also sound, but adding connectives alone does not address its fixed-sort limitation or the finite-witness types.

Do not accept a theorem about host Lean subtypes as #746, a model field asserting the final finite-subobject conclusion, or a finite-cardinality condition on section sets. These alternatives miss independently necessary contracts.

## Exact constructive argument

The reference is [Myers, version 1, section 6.1](https://arxiv.org/html/2205.15887v1#S6.SS1). Definition 6.1.1 distinguishes finite sets, embeddings into finite ordinals, and surjective images of such subfinite sets. Definition 6.1.3 combines subfinite enumerability with decidable equality. Lemma 6.1.5 asserts that subfinite sets are properly finite. Its argument transfers equality decisions along an embedding and uses the identity surjection. No decision procedure for membership appears.

Here is an explicit reconstruction to formalize, with each existential understood propositionally truncated. In a context Γ, let A be a set, let P be an arbitrary proposition family over A, and write B = Σ(a:A), P(a). Suppose first that a finite witness e:A ≃ Fin n is available.

1. The subtype projection i:B→A is an embedding because each P(a) is a proposition. Hence e∘i:B→Fin n is an embedding. Membership in P is not tested.
2. For b,c:B, decide e(i(b)) = e(i(c)) using equality of finite labels. In the positive branch, injectivity of e and i produces b=c. In the negative branch, composition with e∘i sends b=c to a contradiction. This derives decidable equality on B.
3. B itself is the subfinite domain of the identity surjection B→B. For every b, its fiber has the explicit witness (b,refl); insert that witness into truncation. This derives subfinite enumerability.
4. Combine steps 2 and 3 into proper finiteness. If the finite witness was only truncated, eliminate it into this propositional conclusion. Do not return an embedding or enumeration outside the truncation.

The same derivation begins directly with a truncated subfinite embedding A→Fin n and proves Lemma 6.1.5 for A. The subtype theorem is a derived specialization, not a replacement of that general statement.

This proof needs equality reflection for embeddings, congruence, propositional proof irrelevance for subtype equality, equality decisions for finite ordinals, dependent subtype formation, identity maps and their fibers, and propositional truncation introduction/elimination. Finite membership, inhabitedness and a chosen representative of a truncated witness are unnecessary. Decidable equality is itself a proposition in this set-level setting: positive and negative answers cannot both exist, and each branch has at most one proof. If the source represents decisions as a sum type, this subsingleton fact must be established before using truncation elimination into that type.

Definitions involving an existentially quantified set or function cannot simply be declared to be a Lean `Prop` about externally supplied sheaves. Either source code/universe structure must represent the needed witnesses at their actual levels, or an explicitly bounded witness presentation must be given with proved introduction/elimination and comparison to the stated definition. A fixed external n and a supplied global embedding establish a useful special case, but do not discharge general truncated finiteness. A varying internal n can be represented through locally varying finite-ordinal data; a single global numeral is not an adequate replacement.

One possible universe-avoiding witness presentation uses a relation R ⊆ Fin n × A that is total on A and single-valued in A for each finite label. Its domain is a subtype of Fin n and its evaluation surjects onto A. This is a candidate equivalence to subfinite enumerability, requiring proof; it is not the printed orientation of Proposition 6.1.7 and should not silently substitute for the required definitions. The lemma itself does not need that proposition.

## Sheaf semantics and exact obligations

Let T be any smooth sheaf and work in the slice over T. A family is a display p:A→T. A proposition family on A is any closed subfunctor P of A.obj. Its subtype is the associated subsheaf B with inclusion B→A, composed with p. There is no requirement that P be complemented or that B be locally constant.

Finite ordinals are the sheafified constant finite sets, pulled back to the relevant slice. To interpret their decidable equality, construct the complement of their diagonal. Sections are locally finite labels: refine the covers presenting two sections to a common cover and compare the two ordinary labels there. Equal-label pieces factor through the diagonal. Unequal-label pieces factor through its complement. The union is locally exhaustive, and their intersection is the initial subobject. This local construction gives the equality decision for all sections and is stable under restriction. It does not bound the number of sections by n.

If m:B→F is a mono and the diagonal of F has complement N, pull N back along m×m. Since (m×m)⁻¹(ΔF)=ΔB, the pulled-back complement is a complement of ΔB. This derives the equality decision on an arbitrary subobject. For the identity B→B, local image of the top predicate is top, proving internal surjectivity. These facts recover the source derivation above from primitive semantics.

Propositional truncation of a display W→Γ is its local image in Γ. At a section γ over U, truth means there is a covering sieve on which γ has witnesses. Witnesses need not agree on overlaps. Elimination into another proposition is precisely the closed-target local-image adjunction. A finite witness available after a cover is consumed on that cover; the resulting proposition descends. Local equality decisions glue because they are unique, without gluing the finite enumerations that produced them.

For every σ:Δ→Γ, prove that the subtype display is the actual pullback, equality and its complement pull back, and local images obey Beck–Chevalley. This is stronger than merely restricting along site arrows. It must include identity/composition of σ and source substitution. Both arbitrary slice bases and noninvertible substitutions are part of this contract.

If logical connectives are added to the current regular syntax, their semantics must be the sheaf operations:

- Falsehood is the sheaf closure of the empty subfunctor, not the pointwise constantly-false subfunctor. At an empty covered stage the initial sheaf has its unique section.
- Disjunction is the sheaf closure of the union. Different branches can hold on different cover pieces.
- Negation at (U,x) means that for every restriction V→U, truth of P at the restricted x implies local falsehood at V. Pointwise `¬ P(U,x)` is generally not restriction-stable.
- Universal quantification over a display requires all restricted stages and all compatible fiber sections, not just the sections already visible over U.

For the bounded theorem one may instead express universally quantified premises using generic contexts and use an explicit apartness predicate whose disjointness/exhaustiveness laws are derived for finite labels. That reduces connective machinery, but the comparison between these judgments and the intended decidable-equality proposition remains an obligation. Calling an unconstrained relation `neq` would not satisfy it.

## What the existing code establishes

`SquareKit/Internal/Logic.lean` defines model-independent `FormulaCore` with atoms, equality, conjunction and existential quantification, and explicit `Derives`. It has neither dependent type formation nor finite/proposition witness constructors, bottom, disjunction, negation or universal quantification. `Term` only has variables and unary signature arrows. Consequently, a connective-only patch cannot express the entire requested fragment.

`SquareKit/Internal/SheafFormula.lean` interprets existential formulas by `SheafImage.localImage`; `formula_isSheaf` proves closure; `formula_substitution` proves semantic substitution. `SheafSoundness.sound` proves source-rule soundness, using the closed-target image adjunction and Frobenius. These are substantive reusable proofs and already avoid extracting global witnesses.

`SquareKit/SheafImage.lean` gives `mem_localImage`, `witness_arrow`, `adjunction`, `preimage_isSheaf`, `inf_isSheaf` and `frobenius`. `SheafBaseChange.beck_chevalley` works for arbitrary sheaf pullback squares. These are appropriate primitives for subtype/truncation semantics.

`SquareKit/SheafSlice.lean` constructs `Over Γ ≌ ElementSheaves Γ` with actual reconstruction and restriction formulas for every Γ. `SplitSheaf.lean` constructs dependent families, substitutions, context extensions, pullback comparison and arbitrary display conversion. Its header explicitly disclaims source syntax. These modules support the semantic half; they do not alone prove source admission.

`SquareKit/GuardedTheory.lean` provides independent source terms, guarded rules, complete derivation substitution and `Derivation.sound`. `Internal/DependentJudgments/Comprehension.lean` supplies a real guarded comprehension signature and semantic parsing. However its semantic `PathTransport.Typed.StructuralModel` includes base/fiber and identity structure in addition to comprehension, and carries exact substitution equations. I found no existing sheaf adapter by the targeted search. A new adapter and finite/proposition/truncation rule validity proofs are actual work, not satisfied by `NativeTypeModel` or the generic soundness theorem.

`SmoothLocallyConstantGroup.locallyConstantGroup` uses sheafification, with locally surjective constant labels. `SmoothClutchingTorsor.transition_not_constant` is an existing disconnected-stage control. `SmoothQuotientSource.model` is the groupoid path-transport model and does not already supply finite-object or arbitrary-proposition operations.

## Discriminating controls and implementation gate

1. **Arbitrary proposition over a singleton:** for every closed proposition P over T, derive proper finiteness of P as a subtype of the singleton. Identify its inhabitedness proposition with P by the local-image interpretation. No `Decidable P`, cover choosing a global truth value, or local constancy of P may occur in the statement. A non-complemented open subobject of the represented line gives a stronger negative control: proper finiteness must not imply a decision of that proposition.
2. **Empty subtype:** interpret bottom through the initial display; show the source theorem still applies. Check empty-covered stages explicitly to reject pointwise-false semantics.
3. **Disconnected labels:** use the retained punctured-line transition with distinct labels. An equality decision against a constant section must be positive on one component and negative on the other. A host `Classical.decEq` of whole sections returns one global branch and cannot pass this restriction test.
4. **Truncation without witness selection:** use a locally inhabited sheaf without global section. The existing clutching torsor has a `no_section` theorem. Its truncation can be true while no term of the witness display exists. Generic truncation elimination should prove a closed proposition without producing a section. For finite-witness-specific coverage, a nontrivially trivialized finite cover is a further proposed control.
5. **Arbitrary base change:** pull the singleton-proposition case along a noninvertible sheaf map and prove agreement of interpreted source substitution with the actual subtype/local-image pullback. Test composition as well as a single restriction.

The smallest useful gate is a source constructor for an arbitrary proposition family, its dependent subtype, and local truncation, with derived embedding/equality transport and an actual slice interpreter satisfying source substitution. It should pass controls 1–3 before finite-witness packaging is expanded. To close #746, subsequently add the exact truncated finite/subfinite witness argument, retain its source derivation, and run the full build/audit and independent implementation reviews. The gate alone is not completion.

## Risks and limits

Established gaps: the regular syntax lacks necessary constructions; the inspected guarded models do not constitute a sheaf interpreter for this fragment; sectionwise classical decisions and unclosed bottom/union have the wrong semantics.

Plausible implementation risks: exact substitution equations in the guarded host may require additional split-family work; source witness universes may dominate the otherwise short mathematical argument; extending all existing regular formula matches may impose unnecessary maintenance on unrelated clients. A new opt-in source fragment sharing existing semantics can preserve current clients and their assumptions.

Open decision: whether the bounded witness presentation can cover the exact required quantifiers without building a larger source universe. No checked probe in this assessment resolves that choice. No general impossibility or claim of completed #746 implementation follows from this report.
