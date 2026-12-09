# Foundations assessment

Retain the contextual Id/J, Sigma, Pi, local truncation and predicate-code route. Add a small proposition interface that connects source equality proofs to the proposition judgment, plus local disjunction and the bounded finite-display rules. Derive embedding-fiber recovery and span normalization in the source. The existing code has the semantic ingredients for this route, but its current proposition judgment cannot express the needed reasoning from the rules it admits.

This is an independent design assessment, not acceptance review. I inspected the shared brief, spec, relevant repository guidance and actual implementation. I did not read other assessments or previous individual design reports, modify repository files, create issues, contact other sessions or run Lean. All proof outlines below are proposed source derivations, not checked derivations.

## The mathematical target

Myers's Definition 6.1.1 uses an embedding into a finite ordinal for subfiniteness, and a surjection from some subfinite set for subfinite enumerability. Definition 6.1.3 adds decidable equality to the latter condition. Lemma 6.1.5 obtains both properties from subfiniteness. These are internal existential claims; the witness data should remain distinct from their propositional truncations. The implication does not reverse arbitrary subfinite enumerability into subfiniteness. [Myers 2205.15887v1, §6.1](https://arxiv.org/html/2205.15887v1#S6.SS1).

For source notation, write:

```
Fib(f,b)       := Σ a:A, Id_B(f a,b)
Surj(f)        := Π b:B, ||Fib(f,b)||
Surjection A B := Σ f:(A → B), Surj(f)
Inj(f)         := Π x y:A, Id_B(f x,f y) → Id_A(x,y)
Subfinite A    := ||Σ n:Nat, Σ e:(A → Fin n), Inj(e)||
SpanCode A     := Σ n:Nat, Σ P:Pred(Fin n), Surjection (Σ i:Fin n, Holds(P,i)) A
SFEcode A      := ||SpanCode A||
DecEq A        := Π x y:A, Id_A(x,y) ∨ (Id_A(x,y) → 0)
ProperCode A   := SFEcode A × DecEq A
```

Here `A` is a set, and `∨` is propositional local disjunction. `Inj` is being used for maps between sets. Do not silently identify this pointwise injectivity condition with every higher-type notion of embedding. The checked sheaf model is set-valued; it is not a higher-identity interpreter for the later orbifold comparison.

The dependent sum defining `SpanCode` is witness data, not a proposition. Only its truncation is a candidate finiteness predicate. Taking an untruncated `SpanCode` as the finiteness assumption would require a globally selected finite presentation and strengthen the original requirement.

## Exact missing source interface

The following rules suffice for this argument in addition to the existing contextual structural rules, Id/J, Sigma and Pi. Some belong in the general proposition interface and some in an optional finite/set fragment.

1. **Proposition introduction from a source equality proof.** If in context `Γ, x:A, y:A` an authored term proves `Id_A(x,y)`, infer `Γ ⊢ proposition A`. This must use the source proof, rather than accept a host proof of `Subsingleton` as the application author's premise.
2. **Proposition elimination into identity.** From `Γ ⊢ proposition A` and terms `x,y:A`, construct `Id_A(x,y)`. The current proposition predicate is an abstract host predicate and does not itself provide this term. Both directions are needed: introduction recognizes the embedding fiber; elimination equates the predicate proofs in a subtype and the equality proofs in a finite fiber.
3. **Propositional dependent products.** If `B` is a proposition over `Γ.A`, infer that `Π a:A, B(a)` is a proposition. This is restricted function extensionality. It is not a consequence of the current Pi beta/eta fields and arbitrary abstract `T.proposition`: those fields say nothing connecting identity in a function type to pointwise identity. One may instead admit full dependent function extensionality and derive this rule using items 1–2, but full funext is more than this proof requires.
4. **Set-level identity evidence where used.** Supply `proposition (Id_Fin(n)(i,j))` in the context of `n,i,j`. More generally a set hypothesis on `A` means precisely this proposition judgment in the context of two inhabitants. No global UIP axiom belongs in the existing Id/J base. If a general set-valued source extension admits all its identities as propositions, keep that extension optional and state its scope. A richer finite-constructor theory may derive finite setness; it need not be a field on every structural model.
5. **Local propositional disjunction.** Formation, propositionhood, left/right introductions and elimination into a proved proposition, with computation on each introduction and substitution stability. This can interpret directly as the sheafified union already used by `SheafPredicate.join`. Ordinary sectionwise `Or` is the wrong model.
6. **The finite display.** A source natural-bound family and `Fin(n)` formation for an arbitrary term `n`, its local equality decision, finite identity propositionhood, and zero/singleton introduction or elimination needed by the controls. An initial `Fin(0)` with elimination supplies `0`; there is no need to add an unrelated second bottom primitive. If the finite interface supplies only formation and equality, then a separate local bottom with elimination is necessary.
7. **Object-context substitution.** Admit the corresponding constructor substitution laws and proposition reindexing, not only simultaneous substitution of raw syntax metavariables. Proposition reindexing can be derived from items 1–2 and stable contextual equality. Require the new source derivation to use these laws.

Truncation and predicate collection already supply their other required rules. Conjunction is Sigma over propositions; its propositionhood follows from items 1–2 and the derived Sigma path constructor. Implication and universal quantification are Pi. Existential quantification is truncated Sigma. Truth can be the truncation of the singleton. No separate primitive conjunction, implication, universal/existential quantifier, subtype-equality rule, embedding-fiber-proposition rule or span-normalization rule is needed.

For disjunction, a full coproduct plus truncation would also work. Defining it from `Fin(2)` requires a way to form the family choosing its two proposition arguments and sufficient elimination rules. That machinery is not present merely from finite-family formation; adding it solely to avoid a small logical disjunction capability does not reduce obligations.

Items 1–4 need semantic evidence, but not new mathematics about the final finiteness claim. In the actual model, identity is `proofType`, propositionhood is fiberwise subsingleton, and Pi values are compatible families of values over all restrictions. Pointwise subsingleton codomains make those compatible families subsingleton. A collapse term over the double extension evaluates at each actual pair of fiber elements; conversely a fiberwise subsingleton proof supplies such an identity term. These arguments directly validate the proposition interface.

## Authored embedding-fiber proof

Work in arbitrary parameter context `Γ`, with `e:Y → Fin(n)` and source injectivity evidence. Extend the context by `i:Fin(n)` and form

```
F(i) := Σ y:Y, Id_Fin(n)(e y,i).
```

Given `a=(y,p)` and `b=(z,q)` in this fiber:

1. Compose `p` with the inverse of `q` to obtain `e y = e z`.
2. Apply injectivity to obtain `r : y = z`.
3. Transport `p` along `r` in the family `λ w. Id_Fin(n)(e w,i)`.
4. The transported proof and `q` inhabit the same finite-identity family. Its proposition judgment supplies their equality.
5. Use the Sigma path constructor to obtain `(y,p)=(z,q)`.
6. Apply proposition introduction to this authored pairwise equality proof, deriving `proposition F(i)`.

Inversion, concatenation, transport, nondependent action and the Sigma path constructor are source lemmas derivable with J and Sigma elimination. They are not additional model fields. Existing contextual dependent-action code is useful precedent, but a checked typed Sigma path constructor and usable authoring wrappers remain to be demonstrated in this extended signature.

The endpoint `i` stays in the context throughout. This proof does not decide `e y=i`, and its only use of identity propositionhood concerns equality of two already supplied paths with those fixed endpoints. It also does not require a decision about whether `F(i)` is inhabited.

## Normalization with the allowed truncation eliminator

Collect the family `F` to obtain `P : Pred(Fin n)`. Collection beta identifies `Holds(P,i)` with `||F(i)||`. Let

```
S := Σ i:Fin n, Holds(P,i).
a(y) := (e y, |(y,refl)|).
c_i : ||F(i)|| → F(i) := truncRec(identity on F(i)).
r(i,h) := fst(c_i(h)).
```

The target of `c_i` is a proposition by the preceding source proof. Thus this is exactly the restricted eliminator already admitted by `Truncation.eliminationRule`. Its base context is `Γ,i`; the existing nondependent-over-the-truncated-variable eliminator is sufficient. There is no need to strengthen truncation to unrestricted dependent elimination.

Truncation beta gives `r(a(y))=y`. For `s=(i,h)`, the second component of `c_i(h)` proves `e(r(s))=i`. Combine that equality with propositionhood of the transported `Holds` proofs and the Sigma path constructor to prove `a(r(s))=s`. This establishes the source equivalence between `Y` and its collected predicate subtype, with its projection to `Fin(n)` respected.

Given `f:Y → A` with `Surj(f)`, define `g:S → A` by `g(s)=f(r(s))`. For each `a:A`, eliminate the supplied `||Fib(f,a)||` into `||Fib(g,a)||`. An untruncated witness `(y,p)` is sent to `(a(y), ap f (r(a(y))=y) · p)`, then introduced into truncation. This derives `Surj(g)` without selecting a witness of `f` globally.

The reverse direction uses the projection `S → Fin(n)`. Its injectivity is the usual subtype equality proof: transport the second component along equality of first components, then equate the two `Holds` proofs by proposition elimination. Keep the supplied surjection to `A`. Thus the bounded code yields an actual arbitrary-domain subfinite span.

For truncated outer existential claims, eliminate only into `SFEcode A`, which is a truncation and hence a proposition. No equality between presentation codes, predicate extensionality, univalence or universe resizing is required to prove equivalence of the two existence properties. A round trip preserving selected presentation codes would be a stronger contract and is unnecessary here.

## Finite inheritance and the final consequence

For an arbitrary subtype `S=Σ i:Fin(n), P(i)` with proved proposition fibers, derive injectivity of `fst` by the Sigma path argument above. Also derive that `S` is a set: J and Sigma elimination identify its identity type with a base path together with equality of the transported predicate proofs; proposition fibers are sets by the usual J proof, and the resulting identity type is equivalent to the finite base identity type. Transfer propositionhood through these source maps using proposition introduction. This is a required reusable source lemma, not a consequence to omit merely because the sheaf identity interpreter is proof-irrelevant. To decide equality of supplied `s,t:S`, use the finite equality decision on their first components. The positive branch produces a Sigma path. The negative branch takes a proposed path `s=t`, applies `fst`, then contradicts finite-label inequality. Eliminate the local finite decision into the proposition `Id_S(s,t) ∨ (Id_S(s,t)→0)`. The result retains the common parameter context and never decides `P(i)`.

A subfinite `A` is subfinitely enumerable by using its identity surjection; the witness at `a` is `|(a,refl)|`. Normalization converts that span into `SFEcode A`. The same injection into `Fin(n)` pulls back equality decisions. Pi propositionhood proves `DecEq A` is a proposition; derived conjunction propositionhood then makes `ProperCode A` a valid target for eliminating the truncated subfinite witness. This proves the Lemma 6.1.5 consequence.

For a subtype already specified by a code, the subfinite-enumerability witness is directly `(n,P,idSurjection)`. The normalization theorem is still needed to justify that this chosen definition expresses the original arbitrary-domain finiteness condition.

A general finite set described only by a truncated equivalence with a finite ordinal follows by composing its equivalence with an embedding, then eliminating into the same proposition-valued conclusion. Do not require a globally chosen enumeration merely to cover this case.

## Existing evidence and remaining obligations

The strongest retaining evidence is concrete:

- `SplitSheafProposition.lean:38–65` interprets identity at the actual common parameter and proves strict substitution. It does not collapse the endpoint predicate to a decision.
- `SplitSheafTruncation.lean:9–31,43–125` defines fiberwise propositionhood, actual local-image truncation, restricted recursion, beta, context naturality and recovery of a truncated proposition.
- `SplitSheafPredicateCode.lean:15–63` collects arbitrary dependent families and identifies decoding with their local truncation; it already supplies the semantic recovery isomorphism for propositions.
- `SheafDecidableEquality.lean:91–170` preserves the common parameter, handles further restrictions in the negative branch, and proves embedding/subtype inheritance semantically.
- `SmoothFiniteObject.lean:90–130` has an actual locally varying natural object, universal ordinal display and bounded-family equality decisions. This is suitable finite semantics for an arbitrary source `n`, beyond fixed external natural numbers.

The present source gap is visible in `Truncation/Capability.lean:7–19` and `Truncation/Syntax.lean:37–59`: the abstract predicate has truncation introduction but no rule deriving it from a pairwise identity proof, no rule using it to produce identity terms, and no Pi closure. `PredicateCode` only adds propositionhood of decoded families. The current examples exercise computation rules and assumed proposition targets, not the embedding-fiber proof.

`Pi.Stable` exists semantically, but `Pi.Theory` admits formation/lam/unlam/beta/eta, not the stability rules. Truncation and predicate-code capabilities do not expose stable counterparts. Their sheaf implementations have useful naturality theorems, so this is a missing source connection, not evidence of failed semantics. Raw `Derivation.substitute` changes raw variables; it does not by itself prove reindexing of these constructors along a semantic context map.

The universe obligation is narrower than a full universe interpreter. The smooth site and arrows are small, and the current classifier and families have `Type 0` sections; generic Pi/code construction uses `Type (max u v)`. The structural model's host carrier lives at `max u v (w+1)` (`SheafStructural.lean:20`), which must not be confused with source section size. `SpanCode` quantifies over the actual predicate-code family. An original expression `Σ Y:Type, ...` is not admitted by the current grammar. Either supply a genuine bounded source universe, or state normalization as a source theorem schema for every admitted family `Y`, and prove that this schema validates the original arbitrary-domain existential semantics. Do not label the latter a checked internal universe quantifier.

Still missing are the split finite-display interpretation and its comparison with the existing pullback `boundedFamily n`, including constant zero/one fibers; source proofs of the proposition bridge and normalization; source constructor substitution rules; and the interpretation comparison showing the final `DecEq` formula agrees with `DecidableOver`. These are prerequisites to calling the source result complete.

## Discriminating checks

First author the fiber proposition proof with completely arbitrary `Y,e,i` and only injectivity plus finite setness. Its derivation must supply the proposition premise consumed by truncation. A semantic `IsProposition` assumption on the fiber would bypass the central obligation.

Next normalize an arbitrary span, prove both maps between `Y` and the collected subtype, and prove the descended surjection. Check these after an arbitrary context substitution, including the comparison with finite-display pullbacks. This is stronger evidence than adding further standalone beta tests.

Retain the arbitrary-proposition singleton subtype and empty subtype. Include a disconnected parameter with locally changing labels, and one with a locally changing bound `n`; the latter detects accidental use of a fixed external natural number. Require the subtype equality derivation to retain the endpoint predicate and parameter through its typed expression.

Finally retain the existing DP obstruction and a truncation example with local witnesses but no global section. The normalization proof may recover a truncated *proposition fiber*; it must not expose an eliminator that recovers arbitrary truncated witness data. No inference from these results to uniform DP compactness is justified.

No executed build or proof audit is claimed in this report. The recommendation is supported by inspected definitions and the explicit paper-level derivations above; exact-candidate source checking and acceptance review remain with the parent implementation workflow.
