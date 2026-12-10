# Primary sources for the Myers modal model investigation

This note records primary-source evidence for issue #801 at base
`0b282035d3b992582fec63a0d1cae07822fe201f`. It does not select a model,
interpret native Agda crisp judgments, or discharge a Lean proof obligation.
The separate model contract owns the retained source fragment and its relation
to the checkpoint incompatibility. Research and downloads were completed on
2026-12-10.

## Versions and reproducibility

The following PDFs were downloaded and inspected. Page references below use
printed pagination; PDF page numbers are supplied where they differ.
SHA-256 identifies downloaded bytes, not an assertion that an unversioned URL
will remain unchanged.

| Reference | Exact primary download | SHA-256 |
|---|---|---|
| Aagaard, Kristensen, Gratzer, Birkedal, LMCS 20(4):25, 2024 | [Journal PDF](https://lmcs.episciences.org/14929/pdf) | `328fbb0a16ad6ec03006c6ae5b78eff67f4e4e1fbf081ed80222a7395bf9a4d2` |
| Coquand, Ruch, Sattler, MSCS 31, 979–1002, 2021 | [Published PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2E93E381B69109D47AE08F9AD7DED19D/S0960129521000359a.pdf/div-class-title-constructive-sheaf-models-of-type-theory-div.pdf) | `6d7c0ea60140e66740a32db4fc1238a5a967a5ed956aec24ab390c58d13fe53f` |
| Shulman, arXiv:1509.07584v3, 25 April 2017 | [Versioned PDF](https://arxiv.org/pdf/1509.07584v3) | `9d70f582bdba1ed47b089980da0451953e3a801a29b73495f02b6886e6896f60` |
| Shulman, arXiv:1904.07004v2, 26 April 2019 | [Versioned PDF](https://arxiv.org/pdf/1904.07004v2) | `84a8e916f7dfcb462dd5a10d9c535bfe4270cf23882fa02841a7810a0f27e882` |
| Schreiber, author's 2016-12-27 file | [dcct161227.pdf](https://ncatlab.org/schreiber/files/dcct161227.pdf) | `fcfd2ca904e946d23313183791db517bb640f746b81e097104d5fa5c9660254e` |
| Wellen, official KIT doctoral thesis, 2017 | [Repository PDF](https://publikationen.bibliothek.kit.edu/1000073164/4287789) | `1b181cbd2cf4aa79b8b68bdf1b747b809c23545d48bc3e543abdc69dd81da6c2` |

Local downloads, extracted text and `manifest.json` are retained outside the
tracked tree under
`.git/conaled/myers-model-801-20261210/primary-research/`.
The author-hosted cubical-MTT PDF matched the journal PDF byte-for-byte.
Wellen's author mirror returned HTML to the downloader; the official KIT PDF
was successfully inspected instead. It has 95 pages, with Axiom 3.4.1 on
pages 41–42. Shulman's v3 PDF identifies itself on its first page and has
82 PDF pages, despite the abstract page's older 75-page description.

## Cubical modal paths and presheaf models

Theorem 3.2 constructs
`⟨μ | Path_A(a,b)⟩ ≃ Path_⟨μ|A⟩(mod_μ(a),mod_μ(b))`
for universe-classified `A`. Its inverse and recovery computations use paths;
inverse reflexivity computation is propositional. [AKGB, p. 25:9](https://lmcs.episciences.org/14929/pdf#page=9).

Definitions 4.5/4.7/4.9 require:

- Elementary topoi with universe hierarchies, cofibration classifiers and tiny
  **cubical** intervals satisfying strengthened Orton–Pitts axioms.
- Geometric morphisms whose left adjoints preserve the De Morgan interval by
  isomorphism, and map cofibrations compatibly with endpoint equations and
  interval quantification.
- An extensional MTT cosmos, including dependent right adjoints, with
  pseudonatural interval/face coherence.

The right adjoint need not preserve the interval (Remark 4.8). Theorem 4.10
constructs the model from this data, with context structure generally only
pseudonaturally equivalent to the left-adjoint network.
[AKGB, pp. 25:11–14](https://lmcs.episciences.org/14929/pdf#page=11).

Theorem 4.15 constructs presheaf models from a strict mode 2-functor: restriction
and right Kan extension give one route; left Kan extension and restriction
give another only when the left Kan extensions are left exact. Proposition
4.11 uses small categories and the De Morgan cube category.
[AKGB, pp. 25:15–17](https://lmcs.episciences.org/14929/pdf#page=15).

These are conditional constructions. They do not instantiate the smooth
localization or identify the modeled modality with native `Flat`/`box`.

## Constructive localization and modal universes

Section 3.2 considers a filtered family `D_S` of lex modalities. It explicitly
requires `D_S A : U` for `A : U` and preservation of `U`-small maps. Under
these hypotheses, the universe of simultaneously modal types is modal.
[CRS, pp. 983–984](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2E93E381B69109D47AE08F9AD7DED19D/S0960129521000359a.pdf/div-class-title-constructive-sheaf-models-of-type-theory-div.pdf#page=5).

Section 4 starts with small categories `B,C`, a cubical presheaf model on
`B`, and presheaves on `C × B`. The interval is pulled from `B`; cofibrations
have specified closure and decidability properties. A constructive Grothendieck
universe contains `B,C`. Types carry filling operations compatible with
restriction; arbitrary presheaves alone do not supply these operations.
[CRS, pp. 984–986](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2E93E381B69109D47AE08F9AD7DED19D/S0960129521000359a.pdf/div-class-title-constructive-sheaf-models-of-type-theory-div.pdf#page=6).

Section 5.5 turns covering sieves of a Grothendieck topology into a filtered
family of descent-data operations. Proposition 27 embeds ordinary sheaves as
modal objects; Proposition 28 compares the descent operation with sieve
exponentiation. Section 6 constructs the internal sheaf-model translation.
[CRS, pp. 991–992](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2E93E381B69109D47AE08F9AD7DED19D/S0960129521000359a.pdf/div-class-title-constructive-sheaf-models-of-type-theory-div.pdf#page=13).

This construction does not prove that a separately chosen network of modal
adjunctions descends through localization with its units, counits, universe
operations and cubical coherence intact.

## Crisp identity rules

Shulman's Theorem 5.6 allows identity induction when the family, endpoints,
path and reflexivity datum have the stated crisp dependencies. The proof uses
sharp and ordinary identity induction; it is not ordinary identity induction
applied to unrestricted variables. Its stated computation is judgmental.
Theorem 6.1 then gives `(x♭ = y♭) ≃ ♭(x = y)` for crisp endpoints.
[Shulman v3, pp. 35–37](https://arxiv.org/pdf/1509.07584v3#page=35).

Remark 7.5 explicitly leaves categorical semantics of the two-context theory
conjectural in that text, separating its algebraic semantic structure,
syntax initiality, and construction from local geometric morphisms.
[Shulman v3, p. 51](https://arxiv.org/pdf/1509.07584v3#page=51).

This gives an exact rule to compare with source crisp induction. It does not
identify ordinary identity with Cubical Agda Path or supply the source's
uniform crisp-universe input. The source adapter must preserve its actual
judgments and computation strength. The historical remark also cannot justify
a present claim that base higher-topos univalent models are unavailable: the
2019 theorem below addresses that separate base-model question.

## Strict universes for higher topoi

Theorems 11.1–11.2 give a type-theoretic model presentation of every
Grothendieck higher topos. For some regular bound `λ`, there are universes
at inaccessible cardinals above `λ`, closed under the listed basic type
formers and containing specified cell-complex types. The metatheory uses
classical logic, choice and inaccessible cardinals.
[Shulman v2, pp. 3–4, 56](https://arxiv.org/pdf/1904.07004v2#page=56).

Theorem A.26 provides strict stability and strict Tarski universes. The
construction is noncumulative: lifting gives judgmentally isomorphic decoded
types, not judgmentally equal ones (Remark A.28).
[Shulman v2, pp. 64–65](https://arxiv.org/pdf/1904.07004v2#page=64).

Footnote 5 leaves syntax/model initiality outside the proof. Page 29 explicitly
leaves universe closure under parameterized higher inductive types unsettled
in this paper; existence of those types in Theorem 11.2(iv) is a different
claim. Proposition 11.3 proves resizing for sufficiently large universes in
these models; it does not authorize resizing in the repository's fragment.
[Shulman v2, pp. 3, 29, 56](https://arxiv.org/pdf/1904.07004v2#page=29).

Thus base strict universes have an existence theorem. A selected crisp/cubical
modal expansion, source substitution interpretation, and constructive Agda
witnesses remain separate obligations.

## Formal smooth stages and adjunctions

Definition 6.5.5 takes the full subcategory of opposite smooth algebras on
stages `U × D`, with finite-dimensional nilpotent Weil directions from
Proposition 6.5.3. Morphisms are all ambient smooth-algebra morphisms in the
opposite direction. Covers are `U_i × D → U × D`, keeping `D` fixed.
The product notation for objects does not restrict morphisms to a product
category. The underlying Cartesian coverage uses differentiably good open
covers (Definitions 6.4.2/6.4.4).
[Schreiber, pp. 639, 725–726; PDF pp. 665, 751–752](https://ncatlab.org/schreiber/files/dcct161227.pdf#page=751).

Definition 6.5.7 defines formal smooth higher groupoids. Proposition 6.5.8
proves cohesion. Proposition 6.5.10 compares with the **hypercomplete** higher
topos on formal smooth manifolds. Proposition 6.5.11 supplies
`i_! ⊣ i* ⊣ i_* ⊣ i!` along the reduced-site inclusion, with `i_!` fully
faithful and terminal-object-preserving.
[Schreiber, pp. 726–727; PDF pp. 752–753](https://ncatlab.org/schreiber/files/dcct161227.pdf#page=752).

These results specify geometric inputs. They do not supply cubical fillers,
source crisp syntax, a chosen small skeleton/universe bound, or the exact
finite-tuple Kock axiom in the same combined model. Hypercompletion must be
recorded when comparing this presentation with another sheaf convention.

## Infinitesimal coreduction

Wellen separates cohesion's `shape ⊣ Flat ⊣ Sharp` from differential
cohesion's `ℜ ⊣ ℑ ⊣ ℰt` triple. The thesis
uses the middle differential functor. Definition 2.3.1 gives formal Cartesian
stages and the evaluation formula
`ℑ(F)(ℝⁿ × D) = F(ℝⁿ)`.
[Wellen, §§2.2–2.3, pp. 18–21](https://publikationen.bibliothek.kit.edu/1000073164/4287789#page=18).

Axiom 3.4.1 assumes `ℑ : U → U` and units `A → ℑ A`, with idempotence,
dependent elimination into coreduced families, propositional computation,
and identity closure for coreduced types. Definition 3.4.2 derives recursion,
action on maps and unit naturality. These are modality axioms; the stated
identity closure alone is not left exactness on arbitrary pullbacks.
[Wellen, pp. 41–42](https://publikationen.bibliothek.kit.edu/1000073164/4287789#page=41).

This interface supports the thesis's formal-disk geometry. It does not build
a native crisp interpretation or a cubical multimodal universe, and the
inspected sections do not prove the exact requested finite-tuple Kock clause.
Discrete Flat, this coreduction, the first-order dual-number disk and the
whole infinitesimal neighborhood must therefore remain distinct in a model
contract. No inspected tininess theorem identifies every Weil neighborhood
with the cubical interval.

## Remaining checks for a combined instance

The following are investigation obligations inferred from the separation of
the constructions above. This note has not discharged them.

| Boundary | Evidence a constructed instance must provide |
|---|---|
| Site and sizes | Actual algebra morphisms, coverage stability, a chosen small presentation, bounds on objects/arrows/sieves and admitted universe levels. |
| Cubical structure | Interval, face operations, restriction-compatible filling and the mode-exchange equations. |
| Localization | Local-object preservation by the selected functors and a comparison respecting modal composition and units/counits. |
| Slices and substitution | Dependent adjunctions over each admitted context, reindexing/base-change comparisons, triangle laws and coherence. An adjunction on total categories is insufficient evidence for this row. |
| Universes | Small-map closure at each admitted level and compatibility of decoding, lifting, modal operations and localization. No implicit resizing. |
| Source interpretation | Meaning of crisp contexts and substitutions; identification of `Flat` and `box`; the uniform Path equivalence with both inverse laws and required reflexivity/counit/naturality computations. |
| Scalars | A same-model proof of each retained scalar/Kock assumption. A result for another site requires a proved transport comparison. |

The inspected papers do not, by being combined as citations, establish a
compatible instance of all these rows. This is an evidence gap, not a proof
that every revised fragment is impossible. It also does not weaken the
separate checked incompatibility of the unchanged source package. No new
architectural selection, formal proof, or independent acceptance is claimed
by this research note.
