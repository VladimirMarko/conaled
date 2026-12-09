# Bounded source and local witness presentation for #746

This is a read-only design follow-up, not implementation acceptance. I inspected the current `SheafPredicate`, `SheafDecidableEquality`, `SmoothFiniteObject`, `SplitSheafPi`, `SheafSliceFunction` and Mathlib sheaf classifier declarations. I also read the fetched acceptance contract and supplied `ProperFiniteness.agda` excerpt. I have not read the other assessors' reports. Cross-exposure consists of the coordinator's decision to use a bounded source and messages reporting its semantic helpers and Mathlib classifier discovery. Constructor names below are sketches, not existing declarations or checked Lean results.

## Concrete recommendation

Use a dependent source calculus with finite-domain predicate codes. Represent arbitrary subfinite-enumerability witnesses in a proved normal form:

```
SpanCode A = Σ n : Nat, Σ P : PredFin n,
               Surjection (Σ i : Fin n, Holds P i) A
```

This does not quantify over a universe of all sheaves. It does quantify internally over finite bounds, arbitrary finite-domain predicates, and surjections. The predicate is not decidable. Prove that its propositional truncation is equivalent to the original arbitrary-domain subfinite-span definition, rather than calling this normal form the definition without comparison.

The extra proof needed by this representation is image factorization of an embedding. It is constructive: each fiber of an embedding is a proposition, so its truncation can be eliminated back into that fiber. This is permitted propositional elimination with a proved subsingleton target. It does not choose from an arbitrary truncated type.

## Source grammar and primitive rules

Use context-indexed raw syntax plus typing and proof derivations. Existing guarded syntax can host these schemas; alternatively a dedicated bounded intrinsically typed syntax can use the same semantics. Neither source expressions nor derivation constructors should contain sheaf values or semantic validity proofs.

A sufficient type grammar is:

```
Ty Γ ℓ
  parameter A                       -- declared set family
  nat                               -- finite bounds
  fin (n : Tm Γ nat)
  sigma (A : Ty Γ ℓ) (B : Ty (Γ.A) k)
  pi    (A : Ty Γ ℓ) (B : Ty (Γ.A) k)
  proof (φ : Formula Γ ℓ)            -- subsingleton proof type
  predFin (n : Tm Γ nat)             -- code level ℓ+1, see below
```

Formulas need `top`, `bottom`, equality of terms, conjunction, implication, disjunction, `forall A φ`, `exists A φ`, and `holds P i`. Existential and disjunction are propositional. A subtype is `sigma A (proof φ)`, so no additional semantic subtype primitive is required, although an author-facing abbreviation is useful. Context extension and all binders need explicit lifting of substitutions.

Terms need variables, substitution, lambda/application, pairs/projections, proof terms corresponding to logical derivations, numeral bounds, and finite predicate abstraction:

```
collectFin : (Γ, i : Fin n ⊢ φ) → (Γ ⊢ PredFin n)
holds_collect : Holds (collectFin φ) i ↔ φ[i]
```

`collectFin` consumes source formula syntax; it must not accept a host Lean predicate as an embedded term. Arbitrary proposition families are signature parameters, interpreted by arbitrary closed predicates. The finite predicate code binder is what permits a locally supplied, previously unknown family to be part of a witness.

Standard proof rules include equality congruence/substitution, conjunction and implication introduction/elimination, local disjunction introduction/elimination, and dependent universal/existential rules. False elimination targets proof types. The finite-specific equality law is an admissible primitive of the finite-object fragment:

```
Γ ⊢ n : Nat    Γ ⊢ i,j : Fin n
---------------------------------
Γ ⊢ i = j ∨ ((i = j) ⇒ bottom)
```

Its sheaf interpretation must be proved for the universal finite-ordinal family. It is a law of the primitive finite object, not the requested subfinite/proper-finiteness theorem. One can later derive this law from natural-number/finite-ordinal recursors; those recursors are not otherwise needed by this fragment. Include the zero-ordinal elimination and singleton point/equality laws for the required controls.

There is one essential elimination rule beyond ordinary propositional sequents. Let `Tr A` abbreviate `proof (exists A top)`. Admit the usual propositional truncation eliminator:

```
Γ ⊢ isProp B      Γ,x:A ⊢ t : B[weakening]      Γ ⊢ q : Tr A
----------------------------------------------------------------
Γ ⊢ truncRec(q,t) : B
```

Here `isProp B` abbreviates the source formula `forall b b':B, b=b'`. Its proof cannot be supplied as a semantic host hypothesis. Include beta on an introduced witness and substitution compatibility. This rule covers elimination into an arbitrary proved proposition type, including an embedding fiber; restricting elimination only to syntactically declared `proof φ` types would obstruct the image-factorization comparison unless an equivalent rule were derived.

`truncRec` must have an actual syntactic constructor and a sound sheaf interpretation, or be a checked derived operation from an already admitted truncation interface. Do not replace it by a primitive `choose` or by a field stating that spans can be normalized.

Full dependent Π is convenient because `SplitSheafPi` already supplies interpretation and substitution. A smaller implementation could specialize Π to the function and universally quantified witness types listed here. Either choice should preserve these exposed obligations; a helper named `Surjection` cannot conceal semantic input data in source syntax.

## Definitions built from the grammar

The following are source abbreviations, not primitive inference rules:

```
Injective f = ∀ a b, f a = f b ⇒ a = b
Surjective f = ∀ b, ∃ a, f a = b
Embedding A B = Σ f : (A → B), proof (Injective f)
Surjection A B = Σ f : (A → B), proof (Surjective f)
Equivalence A B = Σ f : (A → B), Σ g : (B → A),
                    proof ((∀ a, g(f a)=a) ∧ (∀ b, f(g b)=b))

Finite A = ∃ n : Nat, ∃ e : Equivalence A (Fin n), top
Subfinite A = ∃ n : Nat, ∃ e : Embedding A (Fin n), top
SubfinitelyEnumerable A = ∃ c : SpanCode A, top
DecidableEquality A = ∀ a b : A, a=b ∨ ((a=b) ⇒ bottom)
ProperlyFinite A = SubfinitelyEnumerable A ∧ DecidableEquality A
```

Only sets are interpreted, so injectivity has the intended embedding meaning. Do not claim this is a source embedding predicate for arbitrary higher types.

The logical forms need no decision of `Holds`, no global finite bound and no global witness. `exists` is interpreted by local image. The `Surjective` formula quantifies over all further stages, with local preimages.

## Derive the normal-form comparison

For an arbitrary source set Y, embedding e:Y→Fin n and surjection q:Y→A, define

```
P(i) = ∃ y:Y, e(y)=i
D = Σ i:Fin n, proof P(i)
```

For each i, let `Fiber e i = Σ y:Y, proof(e y=i)`. Injectivity of e and proof irrelevance derive `isProp (Fiber e i)`. Given d:D, its second component is a truncated element of that fiber. Apply `truncRec` with identity branch and the derived `isProp` proof. Let `r(d)` be the first projection of the resulting fiber element, and put `q'(d)=q(r(d))`.

The equation `r(e y, |y,refl|)=y` follows from the truncation beta law, or from fiber subsingletonness. A local preimage y of a:A under q gives a local preimage `(e y, |y,refl|)` under q'. Map that witness inside truncation. This proves `Surjective q'` by source derivation and constructs `(n,P,q') : SpanCode A`.

Conversely, a code `(n,P,q)` yields the actual subtype D, its embedding into Fin n by first projection, and q:D↠A. This is an arbitrary-domain subfinite span. These two operations prove equivalence after propositional truncation. Recovering identical untruncated span records is unnecessary and generally false: the normal form replaces Y by an isomorphic subtype.

This comparison must be retained as a checked source derivation parametrized by arbitrary Y, e and q, with semantic naturality. The large original existential over Y can remain the external statement being compared with this admitted bounded presentation. Explicitly state that the source has admitted its equivalent bounded witness presentation, not a general type universe. If the acceptance interpretation requires the literal universe-quantified source expression, this route does not provide that syntax; adding a general universe would be separate work. The current issue wording requests the needed bounded fragment and permits this route provided the comparison is proved and the universe levels are recorded.

## Derived finite-subobject proof

For the general lemma `Subfinite A ⇒ ProperlyFinite A`, eliminate the truncated subfinite witness only into the propositional conclusion. Within the witness branch `(n,e)`:

1. Use finite equality cases on e(a),e(b). In the equality branch apply injectivity. In the inequality branch compose a hypothetical equality a=b with e to obtain contradiction. This derives `DecidableEquality A`.
2. Construct the identity surjection A↠A by `a ↦ |a,refl|` in each fiber.
3. Apply the proved span normalizer to `(A,e,id)` and introduce existential truncation. This derives `SubfinitelyEnumerable A`.
4. Pair the two conclusions.

For arbitrary P:A→Prop and a finite witness for A, projection from B=Σa:A,P(a) is an embedding. Compose it with the forward map of the finite equivalence, introduce `Subfinite B`, and apply the general source lemma. Finite/subfinite witness elimination remains under a proposition throughout. The finite subtype argument is thus an actual client of the general derivation.

## Variable bounds and actual witness objects

Use `N = sheafify(const Nat)` and the universal ordinal display

```
E = sheafify(const (Σ n:Nat, Fin n))  -- map induced by first projection
p : E → N.
```

For n:Γ→N interpret `Fin n` by its pullback. A section of N need only be locally an ordinary numeral. The existing fixed-n `finiteFamily n Γ` is a specialization: prove its comparison with the pullback over the constant numeral n. It does not alone interpret a witness with variable bound.

For equality, the label set `Σ n,Fin n` has decidable equality. The existing `of_constant_labels` argument applies to E. Pulling its equality decision to each fiber gives the finite-specific source rule. This requires no chosen global numeral and handles empty fibers.

Let Ω be the actual sheaf classifier at a sufficient universe. On the universal ordinal family, finite predicate codes are the dependent function family `Π i:Fin n, Ω`. Membership is evaluation followed by the truth subobject. Predicate abstraction is classification followed by currying. Prove `holds_collect` through the classifier pullback square and Π beta. For variable predicates, the actual domain display is the pullback of truth along evaluation, not a meta-level `Subtype` of arbitrary host propositions.

Surjection objects are proof subobjects of the appropriate function displays. Their defining condition is the internal formula `∀ a, ∃ d, q d=a`. Do not use pointwise surjectivity of section functions. The actual `SpanCode A` display is the composite dependent sum of n, finite predicate code P, function q and its internal surjectivity proof. Its truncation is the local image of this display over Γ. This supplies an actual witness object and local-image interpretation, rather than merely an external existence predicate.

## Universe discipline

The smooth Type-valued site currently has Type 1 objects and Type 0 section carriers. Mathlib's directly constructed Ω has sections in `Type (max u v)`, here at least Type 1. It is not an object of the existing Type 0 sheaf category without a separate smallness theorem. Do not assert that classifier instance or identify these code types.

For a small source level ℓ, predicate codes retain level ℓ+1; finite span codes and proper-finiteness truth inherit the corresponding larger level. The original universe-quantified span also lies above its small domain level. Quantifying over `PredFin` at the larger level therefore need not resize the desired predicate. Record each actual source formation level, including any distinct code/truth levels in the original adapter. This bounded fragment must not overwrite the original `Code`/`Truth` conventions.

A sound semantic implementation can interpret the bounded mixed-level fragment in a sufficiently large sheaf category, explicitly lifting its small data displays. Keep source levels on the syntax and explicit lifting/comparison maps in the interpreter. A common semantic ambient category is not a source resizing rule. Prove that lifted finite ordinals, subtype displays, equality predicates and local images agree with the retained small smooth objects through their actual lift comparisons. The final small-object theorem may be recovered as semantic truth of a closed predicate on the original base; this is not an equality of large source witness types with small source types.

Alternatively, implement mixed-size split families with small proof fibers over larger code contexts. That may avoid lifting some data, but needs more universe plumbing. Nothing inspected establishes either entire route yet. The first semantic prototype should construct one `PredFin 1` context and its decoded subtype at the declared levels; this catches the universe issue before extending the whole syntax.

## Interpreter obligations and implementation order

The required model must construct, rather than assume:

1. Contexts, display comprehension, terms and substitution, reusing `SplitSheaf`.
2. Dependent function formation, beta/eta and substitution, reusing `SplitSheafPi`; dependent sums by display composition with explicit split comparison.
3. Closed logical connectives and quantification. The new bottom/join/implication helpers cover those connectives; universal quantification can use the split Π of proof displays. Its comparison with the stagewise Kripke–Joyal condition must be proved.
4. Truncation as local image, introduction, proposition-target elimination and substitution. For an arbitrary target B with `isProp B`, prove its display is mono and use the local-image factorization/unique gluing construction. The existing image adjunction proves the proof-predicate case; extension to arbitrary proved-subsingleton displays is additional work.
5. Universal finite ordinals, finite predicate codes, membership/abstraction and code substitution, with actual universe levels.
6. Primitive-rule soundness by cases and full derivation soundness by induction; derived-definition substitution and the normal-form comparison.
7. The general subfinite lemma, finite-subtype client and acceptance controls, through those source derivations.

The first concrete probe should combine items 1–5 only for a singleton predicate-code context and a truncated embedding-fiber witness. Require noninvertible base substitution, not just site restriction. Then add variable n and `SpanCode`. This ordering tests the two substantial remaining risks, universe-safe predicate coding and allowed truncation elimination, before spending time on the short finiteness derivation.

No new implementation or validation was performed in this follow-up. In particular, this report does not certify an existing Type 0 classifier, a complete source model, or a compiled normal-form theorem.
