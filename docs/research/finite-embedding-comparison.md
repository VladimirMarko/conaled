# Finite injectivity and the original embedding contract

This work connects the Myers checkpoint's embedding data to the injectivity
consumed by [finite subobject normalization](finite-subobject-normalization.md).
The source construction derives both comparison directions and interprets the
chosen terms. Issue [#830](https://github.com/VladimirMarko/conaled/issues/830)
tracks their acceptance under #746, #806 and #807.

## Original contract and presentation

The [original request](../history/myers/conaled-requirements-2026-12-05.md)
refers to commit `f2ff5bece27786523d97863f225f0100f594c804`.
The supplied `myers-759.tar.gz` checkpoint has SHA-256
`396fa41443becb9912e2a1987261333ae52cc4056751b46cdf49078abb70e1f5`.
Its `Cubical/Functions/Embedding.agda` defines

```text
isEmbedding f = (x y : A) → isEquiv (cong f : x = y → f x = f y)
```

The [Agda 2.8.0.2 builtin](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/data/lib/prim/Agda/Builtin/Cubical/Equiv.agda)
`isEquiv` is a record with
`no-eta-equality`. Its sole field is
`equiv-proof : (y : B) → isContr (fiber f y)`, at universe level
`ℓ ⊔ ℓ′` for `A : Set ℓ` and `B : Set ℓ′`. The source representation here
uses that dependent-function presentation. The checkpoint proves
`isEquiv-isEquiv'-Iso` and `isEquiv≃isEquiv'` in
`Cubical/Foundations/Equiv.agda`: projection and record construction are the
two maps; function recovery is reflexivity, while record recovery supplies
an explicit path through its field. Record eta is not assumed judgmentally.
The checkpoint's comparison uses these equations:

```agda
isEquiv-isEquiv'-Iso f .fun p = p .equiv-proof
isEquiv-isEquiv'-Iso f .inv q .equiv-proof = q
isEquiv-isEquiv'-Iso f .rightInv q = refl
isEquiv-isEquiv'-Iso f .leftInv p i .equiv-proof = p .equiv-proof
```

This reuses the pinned checkpoint proof. It does not claim a new Agda compilation
or a general Agda-to-Lean translation.

The source quantifier order is domain point x, domain point y, target path p,
then a contractible fiber of the actual path action. A fiber center retains
both a path q and a path from its image to p. Its contraction concerns the
whole pair. Ordinary injectivity alone retains only q.

For a finite codomain `Fin n : Type 0`, the path-fiber data still live at
the domain's level ℓ. In `Orbifolds/Association.agda`,
`SubfiniteSpan X n : Type (suc ℓ)` packages `Domain : Type ℓ`,
`inclusion : Domain ↪ Fin n`, and `cover : Domain ↠ X`.
`SubfinitelyEnumerable X` truncates the natural-bound/span package at that
successor level. `Orbifolds/ProperFiniteness.agda` packages this enumerability
with `Discrete X` in `ProperlyFinite X : Type (suc ℓ)`. The embedding comparison
does not lower the universe of these domain packages.

Selected checkpoint members are pinned independently of their extraction location:

| Archive member | SHA-256 |
| --- | --- |
| `myers/vendor/cubical/Cubical/Foundations/Equiv.agda` | `e511e13deb9297dc61be81c407e6f809c7c6d8e696f58286d237b87e47df083e` |
| `myers/vendor/cubical/Cubical/Functions/Embedding.agda` | `7654f746720756f1e3fddf402fcc35ef1d9f96920f03fa277acc8de1c655806e` |
| `myers/src/Orbifolds/Association.agda` | `3ac4e35868345228829ad412b410a89f17681457e9c0d472361dd425e288d196` |
| `myers/src/Orbifolds/ProperFiniteness.agda` | `524de85c9477ac14a62357dbf3e4550a6e8759042af1484f1847233ad5b30e96` |

## Source and interpretation

The generic source constructions use Sigma, Pi and contextual identity
elimination. `Proposition.Embedding.isEmbedding` uses the derived
`Sigma.PathMap.action`; callers do not supply another action or its validity.
`toInjectivityTyped` opens the Pis and projects the chosen fiber centers.
It needs no finiteness or sethood assumption. `Closed.injectivityType` packages
the result as three Pis; opening and closing recover the original source data
by judgmental Pi beta and eta.

The finite adapter retains this derivation into the admitted stable theory.
Its normalizer consumers preserve A, the open bound n and the original map e.
The original-domain inverse is a judgmental substitution equality; the other
inverse is a typed source identity term. No judgmental truncation eta is added.

| Source construction | Smooth-sheaf interpretation | Connection |
| --- | --- | --- |
| `Proposition.Contractibility.isContr` | `SheafFiniteEmbedding.contractibility` | Actual family evaluation |
| `Proposition.Embedding.graph` | `mapFiber` over the generic codomain | Actual fiber evaluation |
| `Proposition.Embedding.isEquiv` | `equivalenceFamily` | Pi of contractible fibers |
| `Proposition.Embedding.pathAction` | `pathAction` | Selected source term evaluated in its identity family |
| `Proposition.Embedding.isEmbedding` | `embeddingFamily` | Uniform family evaluation |
| `Proposition.Embedding.injection` | `injection` | Chosen source center projection evaluated in the injectivity family |
| `Finite.Embedding.Converse.fromInjectivity` | `Comparison.embeddingOfInjection` | Actual chosen source term evaluation via `sourceConverse_eval` |
| Finite normalization | `normalizationIso` | Original-witness environment evaluates to the existing isomorphism maps |

The source syntax has family and term judgments rather than a theorem that
resizes arbitrary universes. Its smooth interpretation uses the existing
small, set-valued sheaf families on the fixed site. The original Agda
embedding and span universes remain explicit provenance; these constructions
do not lower arbitrary large domain choices into the finite predicate-code
universe. The small/large enumerable-witness comparison remains with #746.

The semantic path-action and injection equations use uniqueness of terms in
identity families **in this set-valued model**. They do not impose source proof
irrelevance, identify arbitrary source paths, or prove a general higher-model
comparison. Source action reindexing is separately derived from contextual J,
including the exact production action's endpoint and reflexive equations.

## Path-fiber contraction and the converse

For typed x,y:A and p:e(x)=e(y), the source construction uses

```text
F = Σ(a : A), e(a) = e(y)
P = (x,p) = (y,refl) in F
K = Σ(q : x = y), ap e q = p.
```

`Sigma.FiberPathEncoding` constructs E:P→K by applying the two fiber
projections to a path. `FiberPathDecoding` constructs D:K→P by identity
elimination and transport. The canonical endpoint comparison explicitly uses
`Sigma.Reindexing`. The first coordinate of E(D(t)) recovers the first
coordinate of arbitrary t:K; the existing dependent-pair path construction
then recovers the whole pair when K's second family has a uniform proposition
witness. No sethood of arbitrary A is assumed.

`Finite.FiberPathProposition.targetBodyOpenRetainedUnder` derives that second
witness for finite codomains, including arbitrary parameter substitutions.
It uses the existing finite identity proposition theorem and the generic
identity-of-a-proposition construction. The compared body is the encoder's
exact source expression.

`Sigma.FiberPathClosure` types the closed encoder and proves the first-coordinate
law for its actual application. `Proposition.FiberPathContractibility` combines
that law with the closed decoder and the generic retract construction. Its
`closedContractibilityDerivation` constructs an internal `isContr K` from a
source center and open contraction of P, plus the uniform second-family witness.
These inputs remain explicit in this generic theorem.
`Finite.FiberPathContractibility.contractibleTyped` supplies all three from
finite injectivity: `FiberPathContraction` obtains P's center and contraction
from the proposition fiber, while `FiberPathProposition` supplies the higher
witness. The resulting `finiteWitness` is an explicit source expression under
arbitrary ambient hypotheses. `Finite.Embedding.Converse.fromInjectivity` closes the original graph's Pis
after instantiating the generic endpoints and image path. It requires only
the domain family, finite bound, map and open injectivity derivation, with
arbitrary ambient hypotheses.

`Sigma.EmbeddingGraph.Original.graphTarget` identifies the original path-action
graph with this exact K. `Proposition.Embedding.Fibers` closes its contractibility
under the original three Pis and derives the opening computation.
`Proposition.Embedding.Stable.fromTargetContractibility` performs the retained
graph conversion before closing those Pis. These generic results assume a typed
contraction of K; they do not assume the desired embedding comparison.

In the set-valued sheaf model, `Comparison.comparisonIso` is an isomorphism
between the actual embedding and closed-injectivity family objects over the
base. Both maps have inverse laws and commute with arbitrary parameter maps.
The reverse map constructs contractible path fibers from the open injectivity
section. `ConverseEvaluation.sourceConverse_eval` connects the actual uniform source
term, in the original four-input environment, to this chosen semantic map.
The comparison uses soundness and propositionhood of the embedding family in
this set-valued model; it does not replace the source construction.

## Contextual scope

The source action law `PathMapComparison.ordinaryApSub`, the P/K family laws
`FiberPathClosure.sourceSub` and `targetSub`, and the closed-map application and
recovery laws use typed object-language substitutions. They preserve arbitrary
ambient hypotheses. These laws are separate from schematic substitution of
variables in a syntax recipe.

`Finite.Embedding.pullbackTyped`, `pullbackIdentity` and `pullbackComposition`
allow a chosen typed embedding term to be used after any typed substitution,
with the source unit and composition equations. Their target is the pulled
embedding family. Identifying that entire family with the embedding family
reconstructed from pulled data, and equating the pulled chosen converse with
the recomputed converse, remain stronger source obligations under
[#831](https://github.com/VladimirMarko/conaled/issues/831), within #746.
The semantic family maps have the full arbitrary-map naturality laws described
above; those semantic equations do not supply the missing source equations.

## Controls and remaining work

The native embedding family is proposition-valued, and its projection supplies
injectivity at every local fiber. The `TwoPointCollapse` control uses the
constant two-label sheaf as domain and the finite numeral-one family as
codomain. Two distinct labels at the real point have the same image, so the
embedding family has no global section. Their distinctness is proved using
the finite-label injection at that point.

`SheafFiniteEmbeddingControls` supplies original embedding witnesses for the
finite identity, arbitrary closed subfamilies, a singleton with arbitrary
proposition membership, and empty membership. It checks both normalizer
inverses, base and finite-label preservation, and cover recovery. Empty
membership retains the distinction between an empty-covered stage and a
pointwise empty fiber. The changing-label control recovers two distinct
real-point labels; the parameter-substitution control uses a map proved to
forget a binary coordinate.

The native controls exercise the original-witness normalizer. The separate
source-converse evaluation theorem connects its constructed source input to
the same semantic inverse. The small/large enumerable-witness comparison and
final original finiteness consequence remain #746; Agda integration is unverified.
Exact-candidate build, exhaustive axiom audit and both independent review axes
are required before #830 acceptance.
