# Alternatives assessment: logical source rules

Recommendation: retain the contextual dependent source and add a small proposition interface with checked logical derivations. Use a formula presentation only as a frontend compiled into those families, unless a bounded trial establishes a concrete advantage for independently interpreted formulas. The normalization consumes terms of a proposition-valued embedding fiber, so a separate logical calculus cannot avoid a bridge to dependent terms. The existing constructor route already has the relevant bridge on the semantic side; its source counterpart is the immediate missing work.

This recommendation is conditional on completing the source proof and substitution checks below. Compilation of the present semantic modules does not establish source adequacy for #746.

## Evidence and exposure

I inspected the supplied brief and spec, repository task authority, domain and architectural guidance, language direction, formal-development guidance, applicable skill instructions, and the actual files cited below. This agent has no prior implementation involvement in the supplied context. I did not inspect either other current assessment, contact another session, spawn agents, change repository files, or run Lean/build/audit commands. The findings are source inspection and proposed mathematical constructions, not newly checked proofs.

An initial broad `rg` search inadvertently returned excerpts from prior reports under `docs/research/finite-subobject-design/`, including a few lines from its implementation report and several lines from `source-followup.md`. I did not open those files. This is limited prior-report exposure and weakens the requested isolation; the coordinator should preserve that qualification. The conclusions below cite actual current code and the shared brief rather than those excerpts.

## What the current design gets right

`PredicateCode.Capability` requires real source operations `codes`, `holds` and `collect`; its collection equation decodes a family into its truncation (`SquareKit/Internal/DependentJudgments/PredicateCode/Capability.lean:7`). The sheaf implementation uses the actual classifier, functions into it, and pullback of truth (`SquareKit/SheafPredicateCode.lean:18–59`). This addresses a substantive requirement: arbitrary predicates are objects quantified over in `SpanCode`, rather than host predicates smuggled into an otherwise finite syntax.

`SplitSheafTruncation` recovers a proposition through restricted elimination, with a map over the original base and an inverse (`SquareKit/SplitSheafTruncation.lean:112`). That is precisely the semantic shape needed to recover an embedding fiber from its collected code. Its context naturality and projection equations are already present. No global selection of a witness from a general locally inhabited family appears in this construction.

The extensions preserve the preceding theory by exact reduct (`PredicateCode/Theory.lean:41`, and corresponding Π and truncation theorems). Existing contextual and Σ authors can therefore remain clients of their current assumptions. This is positive preservation evidence, although it does not yet provide the authoring layer for the composite normalizer.

The semantic finite-object code already distinguishes finite labels from locally varying sections, and separates fixed bounds from `naturalObject` and `ordinalBound` (`SquareKit/SmoothFiniteObject.lean:13,82–114`). A new source capability should interpret this universal display rather than reverting to an external natural-number parameter.

## Compare the alternatives at the actual proof boundary

| Presentation | Useful contribution | Obligation it does not remove |
| --- | --- | --- |
| Proposition families inside the contextual source | Reuses Σ, Π, identity, J, truncation, collection, and existing soundness; recovered witnesses are already terms | Must connect the proposition judgment to source equality proofs and admit the needed stability rules |
| Separate formula syntax with proof-family compilation | Can give familiar `and`, `exists`, `forall`, equality and negation notation; can hide repeated derivation bookkeeping | Must prove compilation/substitution and formula-proof-to-term correspondence; the normalizer still lives in the dependent source |
| Separate formula syntax interpreted directly by closed predicates | Matches existing semantic predicate operations and can make propositional entailments compact | Requires a new context/substitution discipline and bridges for atomic equality, proof families, comprehension and recovered witnesses; logical truth alone does not construct `q'` |
| A categorical source of maps, subobjects, images and power objects | Can express the image factorization and descent without a type universe, and may expose weaker requirements than a broad type theory | Requires its own source derivation language and preservation connection to #433 and existing clients; a native categorical Lean theorem alone does not meet acceptance |
| Primitive bounded-span normalization | Makes the application short | Assumes the requested theorem. Reject as a primitive or model field |

The separate formula route has a real possible benefit: a propositional proof can be insensitive to the particular proof-family representation. That benefit matters if clients mostly compose entailments. Here the decisive step exits logical existence into a uniquely determined fiber and then constructs a function. A formula layer interpreted only as `Closed P` needs to prove that its existential and equality statements recover exactly the dependent proof families consumed by the function construction. Giving each formula a proof family and compiling its rules to existing constructors is a smaller correction.

A formula wrapper is not justified solely by shortening surface expressions. Compare the full normalizer, including bridges, substitutions and semantic interpretation. Conversely, existing adapters are not sufficient reason to reject it: a short compiled formula API could be a useful authoring specialization if it removes repeated obligations from actual callers.

## The smallest useful logical extension

The existing Π and Σ operations can already be reused for much of the logic:

- Implication and universal quantification use Π. They need proposition closure of Π when the codomain is a proposition, rather than separate implication and universal-quantifier primitives.
- Conjunction of propositions uses Σ with a constant second family; its proposition status must be derived or supplied by a general closure law with a sound interpretation.
- Existential quantification uses truncation of Σ. Collection already exposes this local existence through predicate codes.
- Falsehood and local disjunction need an actual constructor route. A small bottom/join capability on proposition families is reasonable. Bottom could instead be the empty finite family if its elimination is admitted. Join could be derived from a coproduct and truncation, but adding general coproducts solely to avoid one logical operation is not automatically smaller.

Finite equality decisions require positive and negative branches. A local join with elimination into propositions suffices for the finiteness conclusion. Do not replace local disjunction with sectionwise `Or`, or falsehood with a presheaf that is literally empty at every stage. `SheafPredicate.bottom`, `join`, and `implication` already record the correct empty-stage and restriction behavior (`SquareKit/SheafPredicate.lean:14–80`).

Do not add primitive top, conjunction, implication, existential and universal operations merely because a formula language usually lists them. Determine what derives from the existing families, and expose derived author-facing names.

The necessary new proposition contract is more consequential than these connectives. `Truncation.Capability.proposition` is currently an arbitrary predicate on families, with no operation taking a proof that any two inhabitants are equal to that predicate, and no operation producing equality of proposition inhabitants (`Truncation/Capability.lean:7–19`). Only truncation and decoding currently generate the judgment. The actual sheaf predicate is fiberwise `Subsingleton` (`SplitSheafTruncation.lean:11`), but a source proof cannot invoke that host fact.

Supply a general interface between an internal proof of `∀ x y : A, Id A x y` and the proposition judgment, together with the reverse direction needed to use proof irrelevance. Alternatively give equivalent contextual rules directly on the doubled display. This is a general mathematical boundary, not a field asserting that an embedding fiber is already a proposition. Then derive the fiber result using the embedding proof, Σ equality, and proof irrelevance for equality in the finite codomain.

Keep the assumptions about identity explicit. The present sheaf model has set-valued sections and validates proposition-valued identities. Requiring all identities to be propositions in a new, optional set-valued extension is a bounded solution. Adding that law to the shared contextual identity model would narrow existing higher-identity interpretations unnecessarily. A more general version can require a set judgment only for the relevant codomain and derive what the embedding needs. A source proof of closure of Π propositions may require a bridge from pointwise equality to identity of functions; the current Π beta/eta contract does not itself state such an identity-level principle. Either derive the needed principle from the chosen source equality machinery or admit it explicitly and scope its models. Do not silently identify semantic equality of sections with source identity evidence.

## A discriminating source proof

The first complete probe should take arbitrary parameters `Γ`, a family `Y`, finite bound `n`, a map `e : Y → Fin n`, and a source embedding proof. Work in the context `Γ,i:Fin n` and define

```
E(i) = Σ y:Y, Id (Fin n) (e y) i
P = collect (Fin n) E
D = Σ i:Fin n, Holds P i.
```

For two elements `(y,p)` and `(z,q)` of `E(i)`, compose the endpoint equalities to obtain equality of `e y` and `e z`, use the embedding proof to obtain equality of `y` and `z`, and construct equality of the pairs. Equality of the second components uses the proposition status of the finite codomain's identity family after transport. This proves the proposition judgment for `E(i)` through the general bridge. It must not become an extra hypothesis of the normalizer.

Convert `Holds P i` using collection beta and eliminate its truncation into `E(i)`, in the context containing `i`. The recovered witness gives `r : D → Y` and an equality `r(e y, |y,refl|)=y`. For `q : Y → A`, put `q' = q ∘ r`. If `q` is surjective in the internal sense `∀ a, ‖Σ y, q y=a‖`, map each local preimage to `(e y, |y,refl|)` under the truncation; this derives the surjectivity of `q'`. No chooser `‖Y‖ → Y` is required.

This probe separates the alternatives better than independent beta-rule examples. In a direct formula layer, identify exactly where the proof of unique existence yields the dependent term used by `q'`. In the constructor route, record all remaining source conversions and rule lifts. Implement whichever common authoring helper removes repeated burdens, rather than asking every theorem author to rebuild `Fin`-indexed rule instantiations.

The converse sends a bounded code to its displayed subtype and projection embedding. The comparison needed is equivalence of the truncated existence claims, not equality of the untruncated arbitrary-domain span and normalized code. The domain generally changes to an isomorphic subtype.

An arbitrary family `Y` can remain a schematic source parameter for this normalization lemma. A universe of all sheaf families is not needed merely to write the lemma. However, that does not by itself give an internal source expression quantifying over every witness type. State the contract precisely: a source derivation uniform in any supplied `Y` and span, plus an explicit comparison to the original arbitrary-domain definition. If a full internally quantified original definition is claimed, its binder or universe remains an additional obligation. `PredFin n` solves the bounded normal-form quantification, not universal type quantification.

## Substitution and controls that decide adequacy

There is an established source gap: Π's `Stable` record contains formation/abstraction stability, but Π's theory is constructed from `Capability`, and its admitted axioms do not include those stability equations. Truncation and predicate-code capabilities likewise do not expose all the semantic substitution equations. `PredicateCode.Theory.substitute` substitutes raw syntax variables (`PredicateCode/Theory.lean:54`); it is not the theorem that contextual reindexing commutes with collection, decoding and elimination. Add or derive the latter as source rules and prove the actual sheaf instance. Generic syntax substitution cannot substitute for this requirement.

Use these checks to distinguish a complete solution from the present groundwork:

1. **Composite fiber recovery.** Check the normalizer above as one source derivation whose hypotheses are formation, embedding and surjectivity data. No host `Subsingleton E` hypothesis and no host normalizer may appear.
2. **Noninvertible parameter substitution.** Reindex that same derivation along arbitrary `Δ → Γ`, then check composition of two such maps. Preserve the endpoint equality family through Σ equality and J. A check only on site restrictions or identity maps is too weak.
3. **Arbitrary proposition over the singleton.** Derive properly finite for its subtype without deciding the proposition or producing an inhabitant. This tests that equality of inhabitants is separate from membership.
4. **Empty and disconnected cases.** Retain the empty ordinal's empty-covered-stage behavior. Use changing local labels and a varying natural bound so a fixed global enumeration cannot accidentally satisfy the example.
5. **Finite display comparison.** Connect the source `Fin n` family to the actual pullback of `ordinalBound`, then compare fixed `n` to `finiteOrdinal n`. State the section universe. `smooth_predicate_codes : Sheaf ... Type` in `Examples/SheafComprehensionSource.lean:142` already supports the small smooth classifier; a Type 1 workaround is not required here.
6. **Original-definition comparison and final client.** Instantiate the normalizer in the identity span of a subfinite object, combine the inherited equality decision with subfinite enumerability, and use that theorem for an arbitrary finite subtype. Preserve the existing DP obstruction as a separate control.

## Decision boundary and remaining evidence

Retain the semantic constructions, the classifier codes and exact reducts. Add the proposition/equality bridge, the smallest bottom/join route, and explicit contextual stability. Derive the embedding-fiber proposition and normalizer. Build a thin formula frontend only if the complete probe shows recurring authoring work that it eliminates while preserving a checked translation.

The existing `source_function_beta`, `source_truncation_beta` and `source_collect_beta` examples are evidence that individual admitted rules reach the actual sheaf model. They do not establish this composite derivation, normalization equivalence, variable-bound finite interpretation, or final consequence. No new execution evidence is supplied by this assessment. Acceptance still needs the checked source applications, statement review, candidate build/audit and independent Standards/Spec review required by the task.
