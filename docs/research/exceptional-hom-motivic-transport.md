# Exceptional Hom under real-to-complex base extension

Research for [#573](https://github.com/VladimirMarko/conaled/issues/573), under
[#555](https://github.com/VladimirMarko/conaled/issues/555), 2026-11-29.
This is a paper derivation, with a separately sourced higher interpretation.
It adds no checked Lean theorem, motivic implementation, or author trial.

For the exact real-to-complex route of
[the original argument](six-functor-reusable-argument.md), the canonical
exceptional internal-Hom isomorphism (H) commutes with base extension for every
separated finite-type map and arbitrary motivic spectra. The extra geometric
fact beyond the proper Künneth calculation is that the horizontal maps are
smooth. Smooth projection and base change supply the missing closed and
right-adjoint comparisons. Strong monoidality alone would not suffice.

## Domain, coefficients, and primary sources

Put `S₀ = Spec(R)`, `S₀' = Spec(C)` and `u:S₀'→S₀`. For every separated
finite-type R-scheme Y, set `Y'=Y×S₀ S₀'` and `u_Y:Y'→Y`. Work in `SH(Y)`
with motivic smash product, sphere unit, and its internal Hom. There is no
rationalization, orientation, constructibility, or dualizability restriction
on coefficient objects. All these schemes are noetherian of finite dimension.
For a separated finite-type map `f:X→Y`, use the cartesian square

```text
X' --r=u_X--> X
 |             |
f'             f
 |             |
Y' --q=u_Y--> Y
```

The fiber functors remain `F_Y=q*`, `F_X=r*`. In particular this extends the
route for every Y; it does not replace the original base by just the two fields.
The polynomial presentation `C=R[t]/(t²+1)` is finite free of rank two and has
invertible derivative `2t` in the quotient. Thus u is finite étale, and so are
q and r by base change. They are smooth and proper. The proof below needs their
smoothness, not properness of f. Base change preserves the separated finite-type
condition on f. The original proper formula remains
`ρ_K F_Y(K_Y) λ_K⁻¹ = K_Y'`, equation (T) of the linked report.

The following are the external inputs; subsequent displayed calculations are
derivations in this report. Printed page numbers are used.

| Source | Verified input and locator |
|---|---|
| Cisinski–Déglise, [*Triangulated categories of mixed motives*, arXiv v4](https://arxiv.org/pdf/0912.2110v4) (CD) | Examples 1.4.3 and 2.4.48 identify SH. Definitions 1.1.27, 1.1.29, 1.4.2 supply smooth PF and closed fibers; §1.1.33, pp. 12–13, gives smooth closed exchange. |
| CD, same version | §§1.1.6–17 specify mates and smooth BC. Proposition 2.2.11 and Corollary 2.2.12, pp. 40–42, construct exceptional exchange and PF through compactification; Theorem 2.4.50, pp. 78–79, supplies their invertibility and (H) on this domain. |
| Hoyois, [*The six operations in equivariant motivic homotopy theory*, dated October 22, 2024](https://hoyois.app.uni-regensburg.de/papers/equivariant.pdf) (Ho) | §6.2, equations (6.14)–(6.17), constructs the higher correspondence action. Theorem 6.18 gives PF/Hom; the preceding p. 51 constructs smooth exceptional exchange. Remark 6.21 extends to qcqs schemes for finite discrete G; take G trivial. |
| Scholze, [*Six-Functor Formalisms*, October 2025](https://people.mpim-bonn.mpg.de/scholze/SixFunctors.pdf) | Definitions 2.3–2.5 distinguish the correspondence formalism and its higher target. This is vocabulary for the remaining interface obligations, not the applicability proof for SH. |

CD's summary theorem is about a motivic triangulated category, not only its
rational Beilinson-motive example. Ho's trivial group has order one, so its
`Spec Z[1/d]` restriction imposes no coefficient inversion here. Its exceptional
operations cover separated finite-type morphisms on qcqs schemes, hence the
original domain. We do not extrapolate from the quasi-projective introduction
alone. Both sources are used for their own statements; no independent audit of
all construction proofs or of Ayoub's original volumes is claimed.

## Comparisons and their invertibility

Composition of functors is right to left. Write `m_q:q*(M⊗N)≅q*M⊗q*N`
and similarly for r. Fix the structural pullback isomorphism
`c:f'^*q*≅r*f*`. All adjunctions and structural comparisons below are those of
the cited formalism, rather than unrelated isomorphisms between endpoints.

1. **Ordinary exchange.** Define
   `β_N:q*f_*N→f'_*r*N` as the `f'^*⊣f'_*` transpose of
   `f'^*q*f_*N → r*f*f_*N → r*N`, using c and the counit. Thus

   `ε'_* ∘ f'^*β_N = r*ε_* ∘ c`.

   This is an isomorphism even when f is nonproper: smooth BC applies to q.
   One way to verify the invertibility without confusing mates is to test with
   an arbitrary `V∈SH(Y')` and use `q_#⊣q*`, `r_#⊣r*`:

   ```text
   [V,q*f_*N] ≅ [q_#V,f_*N] ≅ [f*q_#V,N]
              ≅ [r_#f'^*V,N] ≅ [f'^*V,r*N] ≅ [V,f'_*r*N].
   ```

   The middle equivalence is the inverse of smooth BC
   `r_#f'^*≅f*q_#`; transposing its defining unit/counit expression identifies
   the resulting map with β. It is not the assertion that every mate of an
   isomorphism is invertible.

2. **Exceptional exchange.** Let
   `α_A:q*f_!A≅f'_!r*A` be exceptional BC. It is invertible for all such f
   and every base change; CD Corollary 2.2.12 identifies it with ordinary BC for
   proper f and inverse smooth-left-adjoint BC for open f.

   Define `δ_B:r*f^!B→f'^!q*B` by transposing the following map under
   `f'_!⊣f'^!`:

   ```text
   f'_!r*f^!B --α⁻¹--> q*f_!f^!B --q*ε_!--> q*B.
   ```

   In particular its defining equation is

   `ε'_! ∘ f'_!δ_B = q*ε_! ∘ α⁻¹_(f^!B)`.                 (C!)

   The invertibility of α alone does not prove invertibility of δ. The latter
   is the smooth exceptional exchange `Ex^{*!}` of Ho, §6.2, p. 51, for smooth
   q. Ho gives its unit/exchange/counit construction and proves it invertible
   using smooth–proper BC (Corollary 6.12) and compactification. This construction
   agrees with the above transpose: taking its exceptional adjoint cancels the
   adjacent unit and counit and leaves precisely `q*ε_! ∘ α⁻¹`.
   Thus the selected δ is invertible on our full domain. No duality hypothesis
   on B is used.

3. **Closed exchange.** For any smooth `v:Z'→Z`, define

   `χ_v(M,N):v*Hom_Z(M,N)→Hom_Z'(v*M,v*N)`

   as the curry of transported evaluation

   ```text
   v*Hom(M,N) ⊗ v*M --m_v⁻¹--> v*(Hom(M,N)⊗M) --v*ev--> v*N.
   ```

   It is invertible here. For arbitrary `V∈SH(Z')`, smooth PF gives

   ```text
   [V,v*Hom(M,N)] ≅ [v_#V,Hom(M,N)] ≅ [v_#V⊗M,N]
     ≅ [v_#(V⊗v*M),N] ≅ [V⊗v*M,v*N]
     ≅ [V,Hom(v*M,v*N)].
   ```

   Naturality and Yoneda give an isomorphism. Expanding smooth PF, which is
   defined from the unit/counit of `v_#⊣v*`, shows that this isomorphism is χ_v:
   its uncurried map is exactly transported evaluation. This also proves the
   evaluation equation, rather than choosing a new closed isomorphism. CD
   §1.1.33 states this same canonical isomorphism. Apply it to both q and r.
   The test V is arbitrary, not assumed to descend from Z.

The pullback, tensor, unit, β, α, δ and χ cells used below are all invertible.
Units, counits and evaluation maps themselves need not be invertible. We never
invert those maps. Symmetries are the symmetric monoidal structures in SH;
strong *symmetric* monoidality carries the braid used to put the test object
on the left.

## The PF compatibility actually used

Choose the left-test-object convention of the
[checked fixed-map construction](exceptional-internal-hom.md):

`P_f(D,A):f_!(f*D⊗A)≅D⊗f_!A`.

This is the inverse of CD's displayed exceptional PF, with the symmetry
identifications. Let

`d:r*(f*D⊗A)≅f'^*q*D⊗r*A`

be `m_r` followed by `c⁻¹` on the first factor. The needed square is the exact
equality of maps from `q*f_!(f*D⊗A)` to `q*D⊗f'_!r*A`:

\[
 P_{f'}(q^*D,r^*A)\, f'_!(d)\,\alpha_{f^*D\otimes A}
 = (1\otimes\alpha_A)\,m_q\,q^*P_f(D,A). \tag{PF-BC}
\]

Here is a verification with the chosen canonical structures. Factor f as an
open immersion j followed by a proper p, using the compactification construction
underlying CD Proposition 2.2.7. For p, α is its ordinary counit-defined mate
and PF is the inverse of the ordinary projection map, which is also defined
from the counit. Invert the projection isomorphisms in the square, expand the resulting
ordinary projection maps, transpose under `p'^*⊣p'_*`, and use the
β counit equation above. Both composites become the tensor of the transported
p-counit with the identity of the pulled-back coefficient. Monoidality supplies
the associativity and symmetry identifications. For j, `j_!=j_#` and α is
inverse smooth BC. Transpose instead under `j'_#⊣j'^*`: the two composites
are the same unit followed by the tensor comparison. This is the mixed BC/PF
square in CD Remark 1.1.25; the proper version uses §1.1.32.

For `f=pj`, exceptional BC is the composite of the j and p exchanges, and PF
is the composite of their projection maps. These are the composition rules in
CD Corollary 2.2.12. Paste the two established squares and cancel the middle
inverse comparisons. This gives (PF-BC). The construction's compatibility with
changes of compactification, Proposition 2.2.11, makes the equality independent
of the factorization. This proof identifies the chosen PF; an arbitrary natural
isomorphism having PF's endpoints would not establish the square.

For identities the exchange definitions reduce by triangle identities to the
structural identity maps. For a pasted cartesian rectangle, substituting the
definitions of β and δ cancels each intermediate unit/counit pair, giving the
mate for the outside rectangle. The same substitution into transported
evaluation gives composition of χ. Thus ordinary pasting and coefficient
naturality used here are consequences of the canonical maps and (PF-BC).
This is an ordinary coherence calculation, not a claim that equations alone
specify a higher interpretation.

## Transport of the complete H argument

For `A∈SH(X)`, `B∈SH(Y)`, define

`L=Hom_Y(f_!A,B)`, `C=Hom_X(A,f^!B)`, `R=f_*C`.

The original (H) is the specified isomorphism `H_f(A,B):L≅R` characterized by
the natural chain, for every `D∈SH(Y)`:

```text
[D,L] ≅ [D⊗f_!A,B] ≅ [f_!(f*D⊗A),B]
      ≅ [f*D⊗A,f^!B] ≅ [f*D,C] ≅ [D,f_*C].
```

The second step precomposes with P_f. It uses the exceptional adjunction in
step three and the ordinary adjunction in step five. Closedness supplies the
other steps. This is exactly the prior (H) and the fixed-map #695 contract.
All arrows in this chain are bijections; naturality in D gives H and its inverse
by Yoneda. Naturality in A is contravariant and in B covariant.

Put `A'=r*A`, `B'=q*B`. The endpoint comparisons are

\[
\begin{split}
\lambda_H &: q^*L
 \xrightarrow{\chi_q} \operatorname{Hom}_{Y'}(q^*f_!A,B')
 \xrightarrow{\operatorname{Hom}(\alpha_A^{-1},1)}
 \operatorname{Hom}_{Y'}(f'_!A',B'),\\
\rho_H &: q^*R
 \xrightarrow{\beta_C} f'_*r^*C
 \xrightarrow{f'_*(\chi_r)}
 f'_*\operatorname{Hom}_{X'}(A',r^*f^!B)
 \xrightarrow{f'_*(\operatorname{Hom}(1,\delta_B))}
 f'_*\operatorname{Hom}_{X'}(A',f'^!B').
\end{split}
\]

They are isomorphisms, with precisely the variance shown. The transported
conclusion is the canonical-map equality

\[
 \rho_H\,q^*H_f(A,B)\,\lambda_H^{-1}
       = H_{f'}(A',B'). \tag{T-H}
\]

To prove it, let `k:f*L→C` be the ordinary adjoint of H, and let
`e:f*L⊗A→f^!B` be its uncurrying. The defining H-chain says exactly

\[
 \epsilon_!\,f_!(e)
   = \operatorname{ev}_{f_!A,B}\,P_f(L,A). \tag{E-H}
\]

Test the equivalent equation `ρ_H q*H = H' λ_H` by the target H-chain,
starting with test object `q*L`. This is a bijection, so it suffices to compare
the resulting maps `f'_!(f'^*q*L⊗A')→B'`.

For the left side, β's defining counit equation removes the ordinary adjunction
step. The evaluation equation for χ_r removes the internal-Hom step, leaving
the transported e followed by δ_B. Equation (C!) removes δ and the exceptional
adjunction step. Naturality of α then identifies this result with

```text
f'_!(f'^*q*L⊗A') --f'_!(d⁻¹)--> f'_!r*(f*L⊗A)
  --α⁻¹--> q*f_!(f*L⊗A) --q*(ε_! ∘ f_!e)--> B'.
```

Substitute (E-H), then (PF-BC). The composite becomes

```text
f'_!(f'^*q*L⊗A') --P_f'--> q*L⊗f'_!A'
  --1⊗α_A⁻¹--> q*L⊗q*f_!A --m_q⁻¹--> q*(L⊗f_!A)
  --q*ev--> B'.
```

By the defining evaluation equation for χ_q and the definition of λ_H, the
last three arrows equal `ev' ∘ (λ_H⊗1)`. The whole map is therefore the target
H-chain applied to `H' λ_H`. Injectivity of the chain proves (T-H). This checks
the whole argument, including both adjunctions and the selected PF, without
assuming that target test objects come from the source.

Transport also carries the inverse: `λ_H q*(H_f⁻¹) ρ_H⁻¹` is the inverse of H'.
Its inverse equations follow by functoriality and cancellation of endpoint
isomorphisms. The naturality equations in A and B transport by the same
calculation, since α, β, δ, χ and PF are natural in their displayed variables.
This proves transport of the conclusion and its specified map; applying H
independently in two categories would not prove (T-H).

For a concrete nonproper instance use
`j:A¹_R\{0}→A¹_R`. It is separated of finite type and its extension is
`j':A¹_C\{0}→A¹_C`. All comparisons above apply to arbitrary A and B, so this
transports `Hom(j_!A,B)≅j_*Hom(A,j^!B)` outside the proper fragment. Here
`j^!=j*`, but `j_!` has not been replaced by `j_*`. Taking f to be the identity
reduces H to the closed identity and (T-H) to the evaluation equation of χ.
Neither example asserts full Verdier biduality.

## Higher observations: retained data and limits

An equality in the ordinary homotopy category records a component of a mapping
space. It does not select a path between representing maps, much less paths
between such paths. Repeating the ordinary argument after suspension does give
maps on shifted Hom groups, but the collection of those groups is not itself a
specified map of mapping spectra or a coherent transformation.

There is primary-source evidence beyond this ordinary checkpoint. In Ho §6.2,
(6.14) is a functor into symmetric monoidal presentable infinity-categories;
(6.16) is an `(∞,2)` correspondence functor into module categories. Its source
retains proper maps of spans as 2-morphisms, with the stated `2-op` convention.
The footnote on p. 49 makes the extension's uniqueness a contractibility claim.
Exceptional BC and PF are obtained from that functor and its module structure,
and `Ex^{*!}` is an actual transformation of infinity-functors. With G trivial,
Remark 6.21 supplies the same geometric domain used above.

In that supplied enhancement the H-chain can be formed with mapping spaces
(and, by stability, mapping spectra). Its steps are equivalences of these
objects. Our smooth-PF proof of χ and the transpose definition of δ make sense
there as well: adjunction is now an equivalence of mapping spaces, rather than
just a bijection of their components. Thus, *relative to this enhanced
six-operation construction*, the same chain gives H as an equivalence of
objects and transports its mapping-space observations. For an object V of the
target fiber, postcomposition with H' is an equivalence

`Map(V,Hom(f'_!A',B')) ≃ Map(V,f'_*Hom(A',f'^!B'))`.

It carries points, paths, iterated paths, and their compositions. Independently,
q* is an actual infinity-functor and sends any supplied source path to a target
path. These are retained witnesses in the sourced enhancement, not new Lean
objects produced by this report. The comparison with the ordinary derivation
is obtained by taking components, with the same adjunction and evaluation
characterizations.

The following distinctions constrain a future higher implementation:

| Observation or coherence | Evidence and remaining obligation |
|---|---|
| H and inverse, naturality in A/B, ordinary (T-H) | Derived above with explicit endpoint maps and equations. |
| Mapping-space equivalence for H and images of supplied paths under q* | Available using Ho's enhanced operations; no faithfulness or reflection of paths asserted. |
| Chosen path witnessing (T-H), compatible with composition of base extensions | Must use the enhanced BC, module PF, evaluation and adjunction coherences in the proof. The ordinary equality above alone supplies no such chosen path. Ho supplies the ambient coherent operations; this report does not transcribe their full higher compatibility as a new formal theorem. |
| All higher pasting and maps between full six-functor interpretations | Requires retaining the correspondence functor, its module structure, adjoint mates and their higher transformations. A list of natural isomorphisms is insufficient. This remains library/source-interface work under #555/#289. |
| Recovery of a real witness from its complex image | Not proved. Neither (T-H) nor a higher functor supplies descent, conservativity, or an inverse to base extension. |

This assessment therefore identifies actual higher witnesses and their source,
while keeping the paper proof's observation level explicit. The local
[comma-boundary study](groupoid-correspondence-boundaries.md) and
[dependent-cell contract](dependent-correspondence-experiment.md) exercise
selected lower-dimensional witnesses; they are not implementations of Ho's
correspondence functor or its unbounded coherence.

## Controls and scope failures

A direct algebraic control rejects the proposed shortcut “strong monoidal
implies closed.” Take extension of scalars `F=Q⊗_Z−:Mod_Z→Mod_Q`,
`M=⊕_{n≥1} Z` and `N=Z`. The canonical closed comparison is

\[
 \mathbb Q\otimes_{\mathbb Z}\prod_{n\ge1}\mathbb Z
       \longrightarrow \prod_{n\ge1}\mathbb Q.
\]

Every element on the left has a common denominator: it is a finite sum of
rational multiples of integral sequences. The target sequence `(1/n!)_n` has
no common denominator, so the map is not surjective. Yet F is strong symmetric
monoidal, by the usual scalar-extension tensor isomorphism. This is a
mathematical noninvertibility result for an explicit closed comparison. It is
not a claim that χ_q fails for the motivic route: smooth PF proves exactly the
additional property that this module example lacks.

Other boundaries have different meanings:

- Replacing q by an arbitrary scheme map removes the smooth-BC and smooth-PF
  evidence for β, δ and χ. Exceptional α still has general BC. Failure to
  discharge the other hypotheses is an unproved applicability claim, not a
  theorem that every nonsmooth base change fails. Proper f, dualizable
  coefficients, or other hypotheses can give alternative fragments.
- Replacing f by a map outside the separated finite-type class leaves the
  cited exceptional construction's domain. This report cannot invoke H there.
  The absence of that theorem is separate from the explicit noninvertible
  module comparison.
- Applying duality twice requires a dualizing-object/biduality theorem with
  its own coefficient hypotheses. H alone proves no biduality or
  constructibility preservation statement.
- No Betti connection is assessed here. All F_Y are motivic base pullbacks.
  A future `SH(Y)→` topological coefficient category needs its own model,
  geometric base map, exceptional/closed comparisons and compatibility proof;
  it cannot inherit this contract from its name.

## Formalization handoffs and validation

The [local H implementation](../../SquareKit/ExceptionalInternalHom.lean)
already constructs the fixed-map isomorphism and identifies its Hom-chain.
Reuse it. This paper discharges motivic applicability at the cited semantic
level; the Lean construction remains separate.

| Owner | Scoped next deliverable and acceptance |
|---|---|
| [#290](https://github.com/VladimirMarko/conaled/issues/290), coordinated with [#235](https://github.com/VladimirMarko/conaled/issues/235) | Add ordinary transport for the existing fixed-map H: two adjoint squares, symmetric tensor/closed comparisons, evaluation laws, (C!) and (PF-BC); derive (T-H), inverse and variance laws. Include a nonidentity nonthin model and the noninvertible closed-comparison control. Do not require exceptional data of ordinary K/native clients. |
| [#572](https://github.com/VladimirMarko/conaled/issues/572) under #555 | Construct the motivic library needed to instantiate those laws, including smooth pushforward/PF, exceptional compactification and smooth exceptional BC. Accept checked definitions and applicability proofs with the original sphere coefficients and scheme domains, not opaque axioms named after these results. |
| [#555](https://github.com/VladimirMarko/conaled/issues/555) with [#289](https://github.com/VladimirMarko/conaled/issues/289) | Formalize a chosen higher (T-H) path and its pasting against an actual higher correspondence interpretation. Retain mapping spaces, module structure, adjoint coherence and selected paths; recover the ordinary theorem on components. The selected finite-cell #703 work is a distinct precursor, not a replacement. |
| #555 | Select and source a duality or Betti benchmark before adding its extra contract. Neither is a missing premise of this H result. |

These are requirements for later implementation, not claims that new tracker
children have been created or that the full parent programme is complete.
Independent Standards and Spec review belongs to the enclosing implementation
loop.

Statement review checked fibers and variance of all endpoint maps, arbitrary
coefficients, both adjunction directions, the use of smoothness for each inverse,
and the cancellation proof of (T-H). Paper controls are the identity map, the
nonproper open immersion, the arbitrary target test V in the closedness proof,
and the common-denominator counterexample. Source verification read the numbered
CD constructions as well as its summary theorem, and Ho's exceptional exchange
construction and finite-discrete-group extension, avoiding an inference from
its narrower introduction. Document and link checks apply; a Lean build would
not check this paper derivation. No checked mathematics or measured productivity
is claimed by these checks.
