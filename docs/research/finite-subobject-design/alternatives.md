# Independent assessment: alternatives and generality for #746

Assessment base: `251b0bab138f55e8d93d2afdf01f23d4bcccf393` (verified against checkout HEAD). Initial report, 2026-12-09. I inspected the shared brief, repository guidance, the source modules cited below, the retained #746/#747 brief, and Myers's primary text. I did not read another assessor's report, modify the repository or tracker, or run compilation. Proposed constructions below are mathematical/design arguments, not checked Lean implementations.

## Recommendation

Prefer a bounded guarded source presentation of finite objects, proposition families, subtype comprehension and propositional truncation, with an actual sheaf interpretation. Reuse `GuardedTheory`'s derivation, substitution and soundness engine. Reuse the existing closed-predicate, local-image and slice geometry for semantics. Do not require this fragment to extend the entire current Id/J/Sigma theory or to replace the regular formula language.

This is a refinement of candidate B. Its first gate must construct a real sheaf model and a source-derived singleton-subtype theorem. The inspected `DependentJudgments.Contextual` and `Sigma` adapters establish how source admission works, but do not establish that the needed sheaf model already exists. Before adopting a representation, compare a direct display presentation with a split family presentation on this gate. The categorical presentation can express substitution by specified comparison isomorphisms; the split presentation can support strict source substitution. The actual contract determines which comparisons must be proved.

The best reason to retain candidate A is its existing local-image interpretation and proved Beck–Chevalley law. The best reason not to select it as the whole solution is that adding logical connectives does not add dependent types, finite witnesses, or quantification over presentations. The gap is larger than “regular logic lacks disjunction.”

## What the mathematical argument needs

Myers defines subfiniteness using an embedding into a finite ordinal, subfinite enumerability using a surjection from a subfinite domain, and proper finiteness as subfinite enumerability together with decidable equality. Lemma 6.1.5 derives proper finiteness from subfiniteness. These are distinct constructive predicates; the source also warns that finite enumeration alone does not give decidable equality. [Primary source, Definitions 6.1.1 and 6.1.3, Lemma 6.1.5, Warning 6.1.6](https://arxiv.org/html/2205.15887v1#S6.SS1).

For the requested subtype specialization, the derivation can be factored as follows. Given a finite object `F` and a proposition family `P` over `F`, the first projection `S = Σ(x : F), P x → F` is monic because the second component is proof irrelevant. Compose it with an ordinal equivalence supplied inside a truncated finite witness. Equality in `S` is decided by equality of its first components, with equality lifted through the monomorphism. The identity map on `S` supplies the surjective image used for subfinite enumerability. Eliminate the finite witness only into the resulting proposition. No decision of `P x` or existence of an `x` is used. This factorization is my reconstruction, rather than a claim that these intermediate declarations already exist.

There is a useful more general theorem here: monomorphisms pull decidable equality back from their codomain. Prove it from primitive equality, case distinction, substitution and monicity. The subtype theorem then reuses it. Adding that whole theorem as a primitive source rule would conceal the essential argument.

The semantic picture uses a complemented diagonal. For a mono `S → F`, its pullback along `S × S → F × F` is the diagonal of `S`; pulling back the complementary subobject supplies inequality. Finite labels have a complemented diagonal locally. This is a construction of internal decidability, not a choice of decidable equality on each set of sections.

## Comparison of candidates

| Route | Reuse and benefit | Remaining obligation and risk |
|---|---|---|
| A. Extend regular formulas | `Internal/SheafFormula.lean` interprets atoms, equality, conjunction and existence; `SheafContexts.lean` proves actual substitution and existential base change. | `Logic.lean` has fixed simple sorts, unary term operations and no dependent comprehension/type codes. Bottom/disjunction additions alone cannot express the requested finite-object and truncated-presentation constructors. A relational encoding needs its own recovery proof. |
| B. Bounded guarded dependent presentation | `GuardedTheory.lean` already supplies annotation-free syntax, source derivations, substitution and model soundness. `DependentJudgments/Comprehension.lean` demonstrates guarded contexts, types, terms and substitutions. | A sheaf constructor model is new work. Existing structural laws use equalities for reindexing; arbitrary chosen pullbacks normally provide comparison isomorphisms. Construct a split presentation or make the comparison contract explicit. Avoid inheriting unrelated J requirements merely to reuse a convenient namespace. |
| C. Coherent relational presentation of finite partial enumerations | Can avoid a universe of all small sets. The witness is a finite-indexed partial relation with explicit functionality, totality and local existence. Existing closed predicates are a natural interpretation. | Must prove equivalence to the exact embedding/surjection definitions and recover the subtype/projection maps, substitution and local witness elimination. Without that bridge it changes the admitted fragment. A much larger logical extension may cost more than B. |
| Host Lean theorem over sheaf subobjects | Useful semantic helper, with a short categorical proof. | Does not admit source constructors or a source argument. Rejected as completion of #746, though worth retaining beneath the interpreter. |
| Full topos/type-theory framework | Could support all these operations and more. | Neither #746 nor the separate scalar obligation justifies demanding a universal framework before this bounded fragment. No evidence here establishes that the general route would be faster or cheaper. |

Candidate A does not necessarily need unrestricted first-order implication and universal quantification just to prove the mono lemma. A coherent sequent formulation can use free variables for universal closure and an explicit complementary relation for inequality. This is a legitimate alternative to a full intuitionistic logic extension. However, the complementary relation must be proved to represent actual negated equality, and coherent formulas alone still do not supply the dependent finite-witness presentation.

Candidate C deserves a small comparison, rather than dismissal because it differs from the existing source. A relation `R(a,i)` describing a partial enumeration has every `a` related to some `i`, and at most one `a` for each `i`. Its domain is a subobject of the finite ordinal, with its evaluation map surjective onto `A`. Conversely an embedded domain and its surjection give this relation. The recovery must include maps and substitution. This orientation is essential; do not copy Proposition 6.1.7's printed condition without the repository's correction. A relation assigning at most one index to each element describes different data.

## Actual reuse boundaries

- `SquareKit/GuardedTheory.lean`: `Derivation` has explicit hypotheses/rules/equational constructors; `Derivation.substitute` and `Derivation.sound` are already proved. This engine can host the bounded fragment without treating semantic validity as a derivation constructor.
- `SquareKit/Internal/DependentJudgments/Sigma/Theory.lean`: `model` needs both a `PathTransport.Typed.Model` and a Sigma `Capability`. `interpret` does not construct either one. `retain` and `reduct` provide a useful preservation pattern for any extension that actually uses this source.
- `SquareKit/Internal/DependentJudgments/NativeTypeModel.lean`: the inspected native model takes contexts as host types and families as host functions. It is not a sheaf semantics instance merely because its operations are natural in those host contexts.
- `SquareKit/SheafSlice.lean`: `equivalence`, `fiberEquiv`, reconstruction and restriction equations construct arbitrary sheaf slices via the site of elements. They support dependent objects and arbitrary base sheaves, including nonrepresentable parameters.
- `SquareKit/SheafSliceFunction.lean`: actual slice exponentials and their product/evaluation comparisons exist. Their availability should reduce semantic construction work where function data are required; it does not by itself supply a strict dependent source model.
- `SquareKit/SheafImage.lean`: local image is sheafified image, with explicit covering-sieve witnesses and no overlap agreement requirement. This is the relevant behavior for truncation. The adjunction restricts elimination to a closed target predicate, which is precisely the guard that prevents extracting an arbitrary global witness.
- `SquareKit/Internal/SheafFormula.lean` and `SheafContexts.lean`: reuse closed-predicate operations and base-change proofs even if the chosen source is guarded. There is no reason to duplicate their semantic mathematics to obtain a different source presentation.
- `SquareKit/SmoothLocallyConstantGroup.lean`: `constantLabel_isLocallySurjective` and its comments record why constant labels need not exhaust sections. A general finite-label object should not acquire a group assumption merely because the current smooth implementation is packaged for groups. `Fin 0` already rules out that shortcut.
- `SquareKit/SmoothQuotientSource.lean`: `model` is an actual groupoid deformation interpreter. It carries useful path/J source semantics, but is not an arbitrary-proposition-family sheaf model. #747 needs an explicit comparison to this existing interpreter; #746 should not silently redefine it.

## Smallest honest construction and first probe

Start with a source fragment whose primitive constructors include finite labels, arbitrary proposition families, their dependent subtype, equality/case rules, and truncated witnesses with elimination only into propositions. Admit contexts and substitution explicitly. Give finite presentations a local semantics; distinguish a chosen ordinal equivalence from the truncation of the existence of such a presentation.

The model should construct:

1. Relative finite-label objects in each slice and the natural equality decision.
2. Arbitrary closed predicates over a dependent object and their actual subtype display, with projection and proof irrelevance.
3. Truncation as local existential image, and its universal property for closed proposition targets.
4. Substitution comparisons for these objects and maps, their identity/composition laws, and the source interpretation theorem.

Derive the mono equality theorem and then the finite-subtype theorem in source syntax. Only afterward instantiate the smooth slice model. Do not let the model record request the finite-subtype conclusion, the theorem's final soundness, decidable membership, or a global presentation chosen from a truncation.

The discriminating probe should be the same source proof and semantic contract for the competing routes:

- In an arbitrary slice, take `F = 1`, a completely arbitrary proposition `P`, and form its dependent subtype. The source must prove proper finiteness with no decision or inhabitant of `P`. Show semantically that the truncation of its inhabitants is `P` itself.
- Substitute along two composable maps of parameter sheaves. Check the actual subtype projection and truncation comparison, not just an equality between host predicates. Raw `GuardedTheory` syntactic substitution alone does not establish semantic sheaf base change.
- Add a truncated finite presentation whose bound or labelling exists only locally. A model requiring one globally chosen `n` or ordinal equivalence fails this probe. Vary the finite rank on disconnected components as well as the labels.
- Interpret the empty predicate. Its subtype must be the initial object in the slice, with the same theorem still applying.

This probe distinguishes a dependent/local interpretation from a theorem about globally supplied data. If B's strict comprehension adapter becomes the dominant unresolved work, compare C's relation reconstruction on this exact probe before building a generic strictification layer.

## Separating controls and scope risks

**Internal decisions versus sectionwise decisions.** Let a stage be a disjoint union of two nonempty components. Choose two finite-label sections that agree on the first component and differ on the second. They are unequal as whole sections, but become equal on restriction to the first component. Thus a stagewise classical branch reporting inequality cannot restrict to the correct equality branch. An internal decision uses locally varying tags, or equivalently a local disjunction of closed predicates. This counterexample is a paper construction here, not an executed test.

**Arbitrary propositions remain arbitrary.** In ordinary sheaves on the real line, the open positive half-line is a subterminal object whose inhabitance is not internally decidable across its boundary. It embeds into the singleton finite object. Therefore a proposed conclusion making all such subtypes finite, locally constant, or decidably inhabited is too strong. The analogous smooth-slice control must be constructed with this repository's actual site maps rather than asserted by analogy.

**Bottom and disjunction require closure.** A regular-language extension cannot interpret disjunction as pointwise union of subfunctors. Local truth on a cover must glue. Similarly the initial sheaf need not be the constantly empty presheaf: at an empty stage, the empty cover forces a unique section. Use the appropriate sheaf closure, including for bottom.

**Truncation and universes are separate design questions.** An external Lean existential over sheaves does not automatically interpret a source existential over types locally. A universe-free finite relation code may avoid this issue, but needs the reconstruction just described. A direct universe-based presentation must state its universe levels and admissible codes; no resizing is justified by this finite argument.

**Preservation scope.** Retain the current regular-language clients and `SmoothQuotientSource.model` under their original assumptions. A finite set-valued fragment does not establish higher quotient identity semantics or the scalar/Kock clauses. Its exported result should accept a locally supplied mono into finite labels, so #747 can apply it on torsor charts and descend without a global torsor section.

## Validation limits

This recommendation rests on inspected declarations and explicit mathematical counterexamples. I did not compile a candidate, measure implementation cost, prove the split sheaf model, or complete the relational reconstruction. The report recommends a bounded construction and discriminating probe, not acceptance of an implementation. No existing code defect is established by the absence of these new capabilities.
