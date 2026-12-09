# Implementation and use assessment

Retain the existing contextual Id/Sigma/Pi/truncation/predicate-code route. Add a small proposition interface and local bottom/join, then author normalization and finite-subobject inheritance as derived source arguments. A separate formula language would still need bridges to Id, Sigma fibers, function application, truncation elimination and predicate collection. The present task exposes those bridges directly; changing the outer representation does not remove them.

This recommendation is conditional on completing source substitution laws and an author API that can instantiate inherited derived rules with new constructor expressions. Current examples establish individual admitted computation rules. They do not establish that an ordinary author can compose the required proof at acceptable effort.

## Evidence and limits

I inspected the shared brief and spec, repository guidance, actual constructor capabilities/syntax/theories, contextual authoring and dependent-action reindexing, Sigma authoring/stability, the split sheaf proposition/truncation/code/Pi implementations, finite objects, and predicate/equality helpers. I ran file inspections and searches only. I did not run Lean or the acceptance checker, edit the repository, create issues, spawn agents or contact other sessions. The source paths below refer to the frozen working tree described by the brief; the newly added modules remain unaccepted inputs.

An overly broad search for finiteness terminology accidentally exposed matching snippets from the earlier `docs/research/finite-subobject-design/{foundations,implementation,alternatives}.md` reports and the source follow-up. I did not open those reports or read the other current assessments. This incidental exposure limits independence and must accompany synthesis. The findings below are supported by inspected code and the supplied requirements, rather than treated as independent corroboration of those snippets.

## What existing code already buys

- `Sigma/Capability.lean` derives split computation, uniqueness and injectivity from packing/unpacking inverses. `Sigma/Stability.lean` derives unpack and eliminator naturality from formation/pack stability. Reuse these derivations; a new logical interface should not require another independent Sigma eliminator or its full coherence as fields.
- `Authoring.lean`, `DependentActionReindexing.lean` and their imports already distinguish object identity from judgmental equality. `Tm.convert` requires a derived judgmental equation. `Tm.apdSub` preserves transported source and target. These are the right ingredients for subtype identity with its parameter and endpoint predicate intact.
- `Truncation/Syntax.lean` requires `proposition Γ B` before elimination. Its eliminator over `Γ.A` into `B` is sufficient for recovering a fiber from its truncation: place the label in the base context and use that fiber as the target. Dependent elimination over an arbitrary truncation motive is unnecessary for this normalization.
- `PredicateCode` is genuine source coding. `holds A (collect A B) = trunc B` is an admitted judgmental equation. `SplitSheafPredicateCode.collectPropositionIso` demonstrates semantic recovery when B is a proposition. Its proof uses existing truncation recovery, which is the source proof to reconstruct, rather than a new normalization axiom.
- `SmoothFiniteObject.lean` already has `naturalObject`, `ordinalBound`, `boundedFamily` and `boundedFamily_decidableOver`. This supplies a variable natural-bound semantic display. An external fixed `n` is not the only available interpretation.

## Source obligations that are still absent

The current proposition guard is opaque in `Truncation.Capability`. It is not linked to identity witnesses. Consequently an author can assume `proposition Γ B`, or obtain it for truncation and decoded codes, but cannot turn an authored proof that any two fiber inhabitants are equal into that guard. Declaring an embedding-fiber proposition rule would conceal the normalization proof.

Use a small explicit connection instead:

1. From `proposition Γ B`, obtain an object identity term between any two B terms after arbitrary reindexing.
2. From a source term witnessing `Π x:B, Π y:B, Id B x y`, derive `proposition Γ B`.
3. Admit identity-is-proposition only in an explicit set-valued extension or under an `isSet` capability. The selected split sheaf identity is a proof family, so this extension is justified there. Do not strengthen every existing `PathTransport.Typed.Model` client silently.
4. Supply proposition stability and Pi closure. Pi closure for a proposition-valued codomain is justified by the actual function sheaf, but it does not follow merely from the current opaque guard and Pi beta/eta fields. If one derives it through internal `isProp`, expose the required extensionality principle. A scoped proposition-Pi closure law avoids assuming full function extensionality for unrelated clients.

With the bridge, the Sigma equality and embedding-fiber claims become source theorems. Sigma-of-propositions closure can also be derived using Id/J and the bridge, rather than another final-result field.

There is also a concrete substitution gap. `Pi/Syntax.lean` has formation, abstraction, unlam, beta and eta, but no rules for `subTy (pi A B) σ` or abstraction reindexing. `Pi.Stable` and `SheafPi.piStable` supply the semantic equations but are not used by `Pi.model`. The Sigma theory similarly admits its capability without its separate stability structure. Truncation and code source theories lack their semantic stability rules. Their `substitute` functions perform raw metavariable substitution, which is distinct from converting an object-context pullback of a constructor into the same constructor on pulled-back inputs. This distinction is explicit in `Sigma/Theory.lean` and must remain visible.

The finite argument will repeatedly need these conversions after weakening, application and substitution of a varying predicate code. Add a stable source extension using the existing stable semantic capabilities; preserve current theories and their reducts. For codes this must include `codes A[σ]`, decoding with the transported code term, and collection reindexing. `SheafPredicateCode.substitute` explicitly transports across `predicateFamily_substitution`; replacing that operation with bare term substitution would lose a necessary type alignment.

## Smallest useful logical addition

Use proof families as the source propositions throughout. Define conjunction by Sigma, implication and universal quantification by Pi, and existential quantification by truncation of Sigma. Predicate coding remains the existing `collect`/`holds` pair.

Add local bottom with elimination and local binary join with introductions and elimination into a proved proposition. Both are proposition families and stable under substitution. `SheafPredicate.bottom` and `join` provide the semantic meaning. Bottom must retain empty-covered stages, and join must retain local covers. A host `False` family and stagewise `Or` are not interchangeable with these sheaf operations.

This gives the needed decidability proposition:

```
DecEq(A) := Π x:A, Π y:A, Join (Id A x y) (Pi (Id A x y) Bottom)
```

No new implication, forall or existential primitive is needed. For this result a local logical decision suffices; if the public contract demands a selected sum-valued decision, construct and prove the corresponding coproduct comparison explicitly. Do not call a locally inhabited join a globally selected branch.

The finite addition then consists of the natural-bound type, its finite display, finite equality decision, and zero/singleton rules needed by the controls. The finite-subobject conclusion and span normalization do not belong in that capability.

## A concrete authored derivation route

The following is proposed source construction, not executed Lean. Binder notation abbreviates contextual extension, weakening, generic variables and section substitution. Every line has an ordinary contextual interpretation; it does not quantify over models.

For `Γ ⊢ e : Y → F`, work in `Γ.i:F`. Pull Y and e back along its projection, then form

```
Fib(e,i) := Sigma y:Y, Id F (app e y) i
P       := collect F Fib
D       := Sigma i:F, holds F P
```

Application has the existing exact recipe

```
app A B f a := subTm (unlam A B f) (sectionSub Γ A a)
```

Its result type is `subTy B (sectionSub Γ A a)`. Sigma projections are likewise derived from `unpack`, generic variables and structural substitution. Publish these recipes with typing and computation lemmas once.

Given an injectivity term for e, take `(y,p)` and `(z,q)` in the same fiber. Compose p with inverse q to obtain `e y = e z`; apply injectivity to obtain `y = z`. Use J to transport the equality component along this path. Identity-is-proposition identifies the transported p with q. The derived Sigma path constructor now gives `(y,p) = (z,q)`. The proposition bridge turns this constructed `isProp` witness into the elimination guard for `Fib(e,i)`.

Apply truncation elimination in base `Γ.i:F` to the generic identity map of the fiber. It yields

```
recover_i : trunc (Fib(e,i)) → Fib(e,i).
```

Use collection beta to convert `holds F P` to this truncation. Projection after recovery defines `r:D→Y`. Introduction gives `s:Y→D` by `y ↦ (e y, |(y,refl)|)`. Truncation beta and Sigma computation derive `r(s y)=y`. The reverse comparison follows from fiber propositionality and subtype equality; require only the equivalence needed by normalization, not syntactic equality of span records.

For a source surjectivity witness

```
Surj(q) := Π a:A, trunc (Sigma y:Y, Id A (app q y) a),
```

define `q' := q ∘ r`. At a fixed a, eliminate the local q-preimage only into the truncation of the q'-fiber. Send `(y,h)` to `|(s y, h')|`, where h' uses `r(s y)=y`. This derives `Surj(q')` without choosing q-preimages. Pair n, P, q' and this witness to obtain `SpanCode A`, then introduce the outer truncation.

Conversely, unpack a span code and take its explicit predicate subtype D. Its first projection is injective by proposition elimination and the same derived Sigma equality lemma. The existing q and surjectivity term supply the original span data. This is a schematic source comparison for arbitrary Y. The current source has no type universe binder, so it cannot literally write an internal `Σ Y:Universe, ...`. Document the arbitrary-domain side as a source witness schema with checked forward/backward constructions, or add the missing universe machinery if a literal universe-quantified original statement is required. Calling the bounded code definition equivalent without specifying this boundary would overstate source expressiveness.

For subfinite-implies-properly-finite, use the identity surjection and this normalization to construct subfinite enumerability. Transfer the finite equality decision along e: the positive branch uses injectivity; the negative branch sends a proposed domain equality through `ap e` and obtains bottom. Join elimination targets the proposition-valued domain decision. Pi closure makes the whole equality-decision family a proposition. Consequently the outer subfinite witness is eliminated only into properly finiteness, which is a conjunction of propositions. An arbitrary proposition subtype then becomes a client through its projection embedding.

## Author API and discriminating checks

Current author methods are fixed to particular signatures and theories. `Contextual.Tm.j` cannot directly accept a term containing a new Pi/Sigma/code constructor. `Derivation.inl` retains old derivations, but ordinary authors would otherwise rebuild rule substitutions and nested signature injections. Reuse schematic old derivations by lifting them to the final theory, substituting arbitrary final-language expressions, and cutting in the current hypotheses. `GuardedTheory` already provides extension and substitution; `TelescopePresentation.importProof` supplies a specialized proof-of-assumptions replacement pattern, and `TelescopeAuthoring.lean` uses it for another presentation. Generalize that pattern to the final extended signature. Package this once as an inherited-rule instantiation facility and add typed Pi/truncation/code author methods. A new parser is not needed to evaluate this improvement.

Before the complete finite theorem, check one actual source lemma end to end: fiber recovery for an arbitrary embedding into the singleton, with a proposition parameter and a noninvertible base substitution. The author should supply the injectivity proof and use Sigma path, collection beta and truncation recursor combinators. They should not supply a semantic subsingleton proof, a soundness field, `Fin.cases` over rule premises, or a chain of model casts. Failure here distinguishes a missing foundation from recurring author bookkeeping.

Then check the variable-bound normalization and final theorem. Include an empty subtype, a disconnected base where equality decisions change branches, and an endpoint predicate `action(g,y)=x` whose x and y remain in the context. Instantiate the same source derivation in the smooth model. Prove the split finite family compares over its base with the actual pullback of `ordinalBound`; a cardinality assertion or sectionwise finite label type does not supply that comparison.

For smooth sections and codes the relevant level is Type 0, as the brief and inspected declarations state. The larger host universe of the contextual carrier is separate. Universe lifting preserves the cited predicates/local images but does not furnish a type-universe interpreter or resizing. Retain the existing DP diagonal control separately; none of the proposed source rules should infer membership, inhabitation, or DP compactness.

The largest remaining implementation risk is the cost of composing these source derivations through fixed-signature author APIs. The strongest retaining evidence is that the underlying semantic operations, object identity machinery and generic derivation extension already exist. The proposed probe tests that risk before adding a second formula framework.
