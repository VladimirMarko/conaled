# A failed context adjunction for smooth Flat

The #832 candidate takes the smooth constant sheaf of the cubical global
sections of a type. This supports boxing a crisp parameter. **It cannot be
the right adjoint to a context operation on the proposed model.** Countably
many Boolean choices can each be locally constant without the whole sequence
being locally constant. The failure already occurs on one finitely presented
smooth stage.

This is a paper argument at `492b79f1c3e46fe843017d75ddef2f6d08fb37e5`.
The [#801 contract](myers-smooth-modal-contract.md) pins the request and
checkpoint 759. Its ledger accepts `WeilSelectedSourceIncompatibility` and
leaves `WeilFlatPathIncompatibility` pending. Neither result is used in this
proof. No new Lean or Agda check, universe admission or change to the Myers
theorem follows from it.

## The single candidate

Use the [presentation category](../../SquareKit/SmoothPresentationCategory.lean)
in the opposite direction. A code has finitely many real coordinates and
finitely many smooth equations. Keep the quotient algebra and every smooth
algebra homomorphism, including the map to the line given on a dual
thickening by the coordinate x + ε. Use ordinary
[covering-sieve descent](../../SquareKit/SmoothOpenTopology.lean), including
arbitrary small jointly covering principal families and the empty family
on a stage without real points. No hypercompletion comparison is assumed.

In a classical set universe containing the reals, put c = |ℝ|. Each smooth
function in finite dimension is determined on a countable dense subset,
so there are at most c codes and at most c elements per algebra. Maps are
determined on finite generating tuples, hence there are at most c arrows
in total. Index principal families by their image subsets without changing
the generated sieves. There are at most 2^c such families per stage and at
most 2^c sieves. Finite De Morgan cubes and substitutions have countable
syntax. Take the external size bound closed under these power sets and
countable products. These are bounds for the test, without resizing source
universes.

This choice keeps the direct smooth clients. Schreiber's formal Cartesian
site instead uses Cartesian bases thickened by Weil algebras, all ambient
opposite smooth-algebra maps and differentiably good covers at fixed Weil
algebra (Definition 6.5.5 in the [primary texts](myers-modal-primary-sources.md)).
The accumulating locus used below is outside that stage description.
Proposition 6.5.10 uses hypercompletion. We make no transfer of the
counterexample or of geometric adjunctions between sites.

Take B to be De Morgan cubical sets and H to be cubical diagrams of
smooth sheaves, with the intended model retaining ordinary small sheaves
constant in the cube direction, their maps and their actual products.
Require the adjunctions on the underlying categories before selecting
uniform fillers. Define Δ from B to H by smooth sheafification of constants
at each cube, and Γ from H to B by evaluation at the smooth point
`* = op (free 0)`. This retains the cube direction even for crisp parameters.

* Δ ⊣ Γ. Maps from constant presheaves into a sheaf are assignments of
  global sections to labels, since * is terminal by `freeHomEquiv`.
  Sheafification extends these maps uniquely. The unit η sends a label
  to its constant section. The counit ε evaluates local labels by
  restricting and gluing their global sections. The triangles follow on
  labels and then by unique extension. Each covering sieve of * contains
  the identity by [realPoint_lift](../../SquareKit/SmoothRealPointCovers.lean)
  applied to that identity. Thus sheafification there leaves labels
  unchanged and η is invertible. These maps are natural in cube restriction.
* Use a crisp context K in B and an ordinary context X over ΔK in H.
  Crisp substitutions act by Δ and ordinary substitutions by maps over
  them. For closed A a crisp term ΔK → A transposes to K → ΓA.
  Applying Δ boxes it into F A, where F = ΔΓ. Weakening along X → ΔK
  is allowed. An ordinary variable alone is ineligible for `box`.
  The counit recovers the original term, and duplication is ΔηΓ.
* To use F as a cubical MTT modality, propose smooth components Π ⊣ Δ
  and context lock L = ΔΠ ⊣ F. Writing u, v for the proposed unit and
  counit of Π ⊣ Δ, the composite unit would be u followed by ΔηΠ,
  the counit ΔvΓ followed by ε. Require both triangles. For a family
  D → LX the proposed dependent right adjoint is the pullback of FD → FLX
  along the composite unit X → FLX. Sections must transpose both ways
  over X. For f : Y → X, pulling back this family must agree with first
  reindexing D along Lf and then applying the operation over Y, coherently
  for identities and composites. This would follow for underlying slices
  from unit naturality and preservation of pullbacks by F. Selected
  families would also need stable filling and size proofs.

In particular the candidate requires natural bijections
`H(LX,A) ≅ H(X,F A)` for all contexts X and closed targets A. This extra
requirement comes from the chosen semantics (AKGB Definitions 4.1–4.2,
4.7 and 4.9). The source declaration of Flat alone does not require it.

## What the constant sheaf computes

For any code U let Z(U) be its real solution set with the subspace topology.
For a discrete label set S, write LC for locally constant functions. Then

    (ΔS)(U) ≅ LC(Z(U), S).

Here S is also constant in the cube direction. We need the formula on
singular stages, beyond the ordinary domains of
[SmoothConstantOrdinary](../../SquareKit/SmoothConstantOrdinary.lean).

1. [Real point coordinates](../../SquareKit/SmoothOpenCover.lean) identify
   points with solutions. Each pulled-back coordinate has a smooth
   representative, so arrows induce continuous maps. A
   [localization](../../SquareKit/SmoothPresentedLocalization.lean)
   adjoins a reciprocal coordinate, projecting its real locus
   homeomorphically onto the relative nonzero open. Every relative open
   occurs this way by restricting an ambient smooth defining function from
   [openDefining_locus](../../SquareKit/SmoothOrdinaryPullbackCover.lean).
2. LC is a sheaf by `isSheaf_iff_principal`. Matching functions agree at
   each common point by the two lifts of its point arrow. They therefore
   glue uniquely on the open cover. This includes the empty locus.
3. Given any map from constant labels into a sheaf T, extend it to LC
   by gluing the assigned sections over the open fibers of each function.
   On any common test stage for distinct labels there are no real points,
   so T has a unique section by the
   [empty cover](../../SquareKit/SmoothBundleRecovery.lean). Equal labels
   agree by restriction. Pulling back these covers gives naturality by
   uniqueness of gluing, and every extension is forced on the fibers.
   This proves the sheafification property naturally in S. No detection
   of arbitrary sheaf sections by real points was used.

## Failure of transposition

Let K₀ consist of 0 and the points pₙ = 1/(n+1) for n natural. This set is
closed in the line since it is a convergent sequence with its limit.
Apply `openDefining_locus` to its open complement. Setting that single
smooth function equal to zero gives a one-coordinate code U with
Z(U) = K₀. Its representable X is a sheaf by
[subcanonicity](../../SquareKit/SmoothOpenSheaf.lean).

Take A = Δ2 and P = ∏ₙ A in H. Products here are computed sectionwise
since matching and gluing hold coordinatewise. Thus ΓP is the set of
Boolean streams and ΓA is 2, with projections as usual. By Yoneda the
comparison F P → ∏ₙ F A on maps from X is

    LC(K₀, (2^ℕ)discrete) → ∏ₙ LC(K₀, 2)
    g ↦ (prₙ ∘ g)ₙ.

Each singleton {pₙ} is clopen. Take its indicator in coordinate n. A lift
would have the zero stream at 0 and the nth unit stream at pₙ. Every
neighborhood of 0 contains some pₙ, contradicting local constancy into
the **discrete** set of streams. For finitely many bits the comparison
does succeed by intersecting their neighborhoods. Giving streams the
product topology instead would change the constant sheaf calculation.

Now transpose each indicator X → F A to LX → A, pair the resulting maps
into LX → P and transpose back. Naturality in the projections forces
the missing lift. Hence **no L works for this F**. The same product for
Δ alone rules out Π ⊣ Δ. Only an external family of maps into a retained
small product was used. There is no need for infinitary source syntax.
Even recovery up to paths cannot identify different labels in these
discrete targets. The argument also applies to a higher presentation
retaining these mapping sets into discrete objects and this product.

## Source obligations and disposition

The [pinned literature](myers-modal-primary-sources.md) sets the entry
conditions. AKGB Theorem 4.15 addresses presheaves with a strict mode
diagram and requires left exactness in its left Kan variant. It cannot
transport the failed adjunction through this localization. Theorem 4.10
requires the cosmos first, including left-adjoint interval exchange,
compatible faces and interval quantification. Consequently Theorem 3.2
cannot supply the source comparison by this route. CRS §5.5 Proposition
27 supports the ordinary discrete controls. Its §3.2 modal universe
argument needs filtered lex descent preserving universe members and small
maps. It cannot restore transposition. No closure at any joint source
level is inferred.

| Retained judgment or client | Interpretation required and result |
|---|---|
| Ordinary contexts, substitutions, inductive identity and J | Keep the [finite model](../../SquareKit/SmoothFiniteModel.lean) with its original laws. Its propositional identity families cannot test cubical Path. |
| Direct scalar client | Keep [SmoothOpenSite.kl](../../SquareKit/SmoothOpenKL.lean), the affine exponential isomorphism with inverse and derivative using proved scalar sheafness and subcanonicity. No modal premise is added. |
| `Crisp.agda` | The closed boxing calculation survives. Ordinary dependent `flat-elim` with constructor computation, map identity and composition, counit naturality, both duplicate counits and coassociativity must hold under legal substitutions. The proposed lock fails before this source interpretation. |
| `CrispFlat.agda` | Separately require crisp `CrispFlatInduction` for a motive depending on a crisp Flat value and `CrispFlatComputation` for propositional beta. The motive `duplicate u ≡ box u` tests eta and its box law. Ordinary outer elimination then uses eta for `duplicate-counit` and the inverse of `flat-idempotent-equivalence`. Semantic idempotence alone does not run this client. |
| Cubical Path at ℓ | #802 must derive crisp uniform E taking `Flat (Path A x y)` equivalently to `Path (Flat A) (box x) (box y)`, with both recovery paths and reindexing. The failed lock leaves E itself undecided. |
| `CrispIdentityFromFlatPaths` and `CrispFlatPathCoherence` | #803 must consume E, recenter the contraction to derive crisp J with propositional beta, and recover a coherent comparison with reflexivity, counit and naturality. No equality of the reconstructed comparison with E is required. |
| Higher control | Require a localized pointed type with a certified nonidentity loop, for example the generator in a delooping of the two-element group. Test the boxed loop, counit and both E recoveries after localization. This remains unexecuted because the model fails earlier. |
| Levels | Keep Code at successor and Truth at double successor, with both crisp Flat rules and E in successor-level rule spaces. Require decoding, lifting, reindexing and lawful uniform filling for Σ, Π and Path at every admitted level, without resizing. |

The #801 exclusions remain in force, including RealFlat, crystalline
preservation, the selected tiny comparisons and general Weil assumptions.
For #748 even on this same site, transfer requires preserving the exact
internal finite-tuple clause under substitution, including nontriviality,
negation of simultaneous zero and truncated local existence of an invertible
entry. Otherwise a separate proof in the constructed model is necessary.

All three design assessments retained the boxing adjunction and rejected
the extra lock. The positive contract stays with #832. Any future proposal
using this lock must explain how it handles the exhibited product before
#802 takes on modal exchange, localization, filling, small maps and E.
#803 still owns native substitution and computation. Neither positive
issue is activated and #806 R4 and #807 remain open.
