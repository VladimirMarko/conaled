# Implementation and use assessment for #746

Assessment base: `251b0bab138f55e8d93d2afdf01f23d4bcccf393`, confirmed against the checkout. This is an independent initial assessment. I read the shared brief and inspected the named code; I did not read other assessments, modify repository files, run a compiler, or consult other agents. Suggested declarations below are interface sketches, not checked implementations.

## Recommendation

Retain the existing sheaf constructions and use a bounded guarded source fragment, with its own explicitly constructed sheaf interpretation, as the leading implementation candidate. Reuse `GuardedTheory` itself rather than immediately extending `DependentJudgments.Sigma.theory`. The latter imports more model structure than this argument needs. This recommendation is conditional on an early experiment admitting arbitrary predicates, their actual subtype displays, and local truncated elimination with semantic substitution. A new record of host propositions about finite objects would not pass that experiment.

The strongest evidence for the guarded route is that `GuardedTheory.lean:90–150` already separates rule validity, syntactic derivation, substitution of derivations, and soundness. `DependentJudgments/Sigma/Theory.lean:14–79` demonstrates a real constructor extension: each rule receives its own semantic proof and old derivations are retained by a reduct. That pattern is worth preserving. It does not establish that the existing concrete models support #746.

The ordinary semantic argument is short. An arbitrary subobject of a finite ordinal inherits equality decisions by pulling back the finite ordinal's equality/complement partition. Its identity map supplies a surjection from a subfinite object. Local finite witnesses may be eliminated into these proposition-valued conclusions. This matches the proof of Lemma 6.1.5 and the relevant definitions in [Myers, section 6.1](https://arxiv.org/html/2205.15887v1#S6.SS1). It does not decide membership in the subobject or its inhabitation.

## What the inspected code actually supplies

| Existing interface | Reusable mechanism | Remaining work |
| --- | --- | --- |
| `Internal/Logic.lean:14–76` | Independent many-sorted terms, formula syntax, and explicit derivations | Terms have only variables and unary operations; sorts are fixed. Formulas have equality, binary atoms, conjunction and existential quantification. There are no dependent subtype/finite-object constructors, disjunction, falsity, implication or universals. |
| `Internal/SheafFormula.lean:72–112`, `SheafSoundness.lean:32–81` | Closed predicate semantics, local existential images, source soundness | Soundness covers exactly that regular fragment. Merely adding a finite predicate atom supplies no internal finite-object construction or equality decision. |
| `SheafImage.lean:14–100`, `SheafBaseChange.lean:23–48` | Local witness sieves, image adjunction into closed targets, Frobenius, arbitrary pullback Beck–Chevalley | Bundle these into the new proposition/subtype interpretation; do not replace them with stagewise existence. |
| `Family.lean:16–98`, `SheafFamily.lean:16–92` | Actual display maps, sections, pullback substitution, identity/composition comparisons | These use isomorphism comparisons for reindexed objects, not strict equality of chosen pullbacks. |
| `SheafSlice.lean:16–70` | Equivalence between arbitrary sheaf slices and sheaves on the element site; reconstruction over the base and actual section fibers | This is a semantic slice API, not a source-language model. It permits generic site proofs to apply in arbitrary slices. |
| `GuardedTheory.lean:68–150` | Annotation-free syntax, guarded rules, source substitution and soundness | Object-level propositions and local truncation still need operations and verified rule interpretations. |
| `SmoothQuotientSource.lean:18–19` | Existing Id/J interpreter on a quotient groupoid with a deformation family | This interpreter is not the arbitrary sheaf-slice interpreter sought here. |

`Internal/PathTransport/Model.lean:7–57` makes the dependent-model cost explicit. Its `StructuralModel` already requires a chosen base/fiber, identity and reflexivity, strict `subTy_id`/`subTy_comp`, and dependent section equations. `Contextual.theory` further uses `PathTransport.Typed.Model`, which adds contextual J. The native instance and groupoid instance discharge these requirements with their own representations. Their existence does not discharge them for `Over Γ` with chosen sheaf pullbacks.

This is an established interface mismatch, not an impossibility result. A split family or local-universe presentation could make a larger model possible. For this argument, that construction would need a separate benefit to justify it. Existing quotient consumers should keep their current assumptions.

## Concrete semantic seams

1. **Closed predicates and subtype displays.** Introduce a small wrapper for a `Subfunctor A.obj` with its sheaf proof, or use the two existing arguments consistently. Expose `pullbackPredicate`, `subtypeSheaf`, its inclusion, section membership, and the pullback comparison of subtype displays. Build the subtype as the actual sheaf of sections satisfying the predicate, with `Subfunctor.ι` as inclusion. Prove its monomorphism and the universal factorization property. No `DecidablePred` field belongs here.

2. **Local propositions.** Export closed bottom, binary join, and the implication/negation operation required by the chosen source rules, together with pullback laws and introduction/elimination properties. Existing `localImage` and its adjunction provide existential/truncation semantics. Source proof contexts should denote closed predicates or proposition displays, and a proof should denote their inclusion/section, so a source existential cannot silently become an actual global witness.

3. **Finite labels and equality.** Provide a finite ordinal sheaf for every natural number and a constant-family display over arbitrary Γ. Use the Type-valued `constantSheaf` construction on the smooth site; `SmoothLocallyConstantGroup` supplies the related group construction and local-surjectivity pattern, not a general `Fin n` API. Construct a local equality decision or complemented diagonal for these finite objects. Derive the decision for arbitrary mono domains by inverse image. This preserves local variation of labels and needs no decision of the domain predicate.

4. **Source fragment.** Define operations/judgments for contexts, displays, predicates, comprehension/subtype, maps, finite ordinals, logical constructors, and local/truncated witness introduction and elimination. Give explicit derivations of mono equality reflection, inheritance of a decision, identity surjectivity, and the final conjunction. Do not add a `subfinite_is_properlyFinite` primitive rule. Interpret each primitive independently using the preceding APIs and `GuardedTheory.Derivation.sound`.

5. **Substitution contract.** Distinguish `Derivation.substitute` from pullback of semantic contexts. The former only substitutes raw syntax. Prove the latter using the subtype pullback comparison, closed-predicate pullback, and `SheafImage.beck_chevalley`; include identity/composition comparisons. A source implementation retaining strict equality judgments for families must either use a split semantic representation or expose comparison judgments. An isomorphism between pullbacks cannot discharge a strict family-equality rule by naming it equality.

This decomposition gives builders one set of semantic closure proofs and gives authors source constructors plus a reusable derivation. It also leaves the existing regular semantics useful: its existential proofs can be consumed directly, and a subsequent syntax embedding should recover the admitted regular fragment rather than silently duplicating its laws.

## Correctness traps visible at this boundary

**Closed bottom is not raw stagewise false.** Mathlib's `Subfunctor.bot_obj` is the empty set at every stage. On sites with empty covers, that raw subfunctor is not the bottom sheaf predicate. Use its sheaf closure. Likewise a join of closed predicates generally needs closure. The empty-subtype control must exercise this at an empty stage; simply showing no element at a nonempty stage misses the problem.

**Internal inequality is not failure of equality of two whole sections.** Two distinct locally varying sections may become equal after restriction to one component. A stagewise `Classical.decEq` result cannot give a restriction-stable equality decision. For finite sheaves, the equal and unequal regions form the local partition to use. The decision should be interpreted by a sheaf map or closed predicates with the appropriate disjointness/cover law.

**The quantification over witnesses remains a design obligation.** Exact subfiniteness and subfinite enumerability include truncated existence of a bound, embeddings, and a witness type. A fixed global natural number and a selected global subtype represent only selected presentation data. A guard saying a host family is subfinite, justified by a host existence proof, is also insufficient source admission. Before committing to the fragment, write its actual quantifier/binder or witness-context rules and give their local semantic interpretation. Track the universe of witness families explicitly. The inspected code does not already provide a universe of small sheaf families, and this assessment does not establish that one is necessary: a well-scoped schematic presentation with local witnesses may suffice, but its introduction/elimination and substitution must be proved.

**No general finite-section-cardinality theorem should be required.** `LocallyConstantSheaf.data` uses `LocallyConstant U A`; disconnected stages may have more sections than elements of A. `SmoothLocallyConstantGroup.constantLabel` explicitly permits locally varying labels. The semantic theorem concerns a finite object internally, not the cardinality of all its sections.

## Discriminating experiment and implementation order

First admit the following open-parameter source argument through the proposed model: for arbitrary Γ, a finite label family F, and arbitrary closed predicate P on F, form A = {x : F | P x}, derive the inherited equality decision and the identity-surjection witness, and pull the complete derivation back along an arbitrary σ : Δ → Γ. Require interpretation of the actual subtype inclusion and proof predicates. This separates usable source admission from an external theorem about a named host subtype.

Run it with F = 1 and arbitrary P, F = 0, and two labels on a disconnected stage whose equality changes after restriction. Require the singleton case to expose no decision or inhabitant of P. Require the empty case to use the sheaf's actual bottom. Then repeat with only locally supplied finite/embedding witnesses, eliminating the truncation into proper finiteness without selecting a global witness. This last check decides whether the bounded guarded route covers the exact requested definitions or only a selected-presentation specialization.

Only after those checks should the final Myers derivation and its consumer-facing theorem be fixed. Add named regular-fragment recovery where syntax is shared, and retain the original Id/J quotient consumer checks unchanged. The construction should not depend on scalar/Kock semantics or a global torsor section.

## Evidence limits

These findings are from source inspection and paper-level arguments. No scratch Lean theorem was compiled and no project acceptance check was run. I confirmed the base revision and inspected actual constructors, rules, and semantic operations; I did not exhaustively search every historical model. The precise universe-safe source treatment of truncated witness types and the cost of splitting sheaf family substitution remain open. They are reasons for the proposed discriminating experiment, not evidence that the mathematical construction is impossible.
