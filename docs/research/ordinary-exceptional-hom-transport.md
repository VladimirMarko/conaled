# Ordinary exceptional internal-Hom transport

The existing exceptional internal-Hom isomorphism transports through compatible
ordinary, tensor and exceptional squares. The construction uses the selected
projection formula (PF), with independently chosen ordinary and exceptional
adjunctions in each setting. Its endpoint maps, variance and composition laws
are derived from mates. This is the ordinary transport milestone of
[#555](https://github.com/VladimirMarko/conaled/issues/555), under #290/#235;
it does not complete the parent programme.

## Contract and proof

[ExceptionalHomTransport](../../SquareKit/ExceptionalHomTransport.lean) takes
`q : D ⥤ D'`, `r : C ⥤ C'`, and natural left squares

```text
c : q ⋙ pull' ⟶ pull ⋙ r
gamma : r ⋙ shriek' ⟶ shriek ⋙ q.
```

The second square points in the direction of the paper's `alpha` inverse.
[TensorComparison](../../SquareKit/ClosedComparison.lean) supplies tensor maps
natural in both variables, `F T ⊗ F A → F (T ⊗ A)`. Its `ofMonoidal` builder
uses native lax-monoidal multiplication. The core does not require invertible
tensor maps or the Cartesian structure of Mathlib's `expComparison`.

For coefficient A, the two left squares have components

```text
s1(T) = (1 ⊗ gamma_A) ; mu_q
s2(T) = shriek'(c_T ⊗ 1) ; shriek'(mu_r) ; gamma_(pull T ⊗ A).
```

`Compatible` requires the genuine selected-PF equation
`s2(T) ; q(PF_A(T)) = PF'_(r A)(q T) ; s1(T)`. Naturality of a chosen PF does
not imply that an interpretation preserves that choice. Neither compatibility
of the final H maps nor either endpoint identification is a supplied field.

`left_mate` identifies the mate of s1 with the closed comparison followed by
native internal-Hom precomposition with gamma. `right_mate` identifies the
mate of s2 with the ordinary mate beta, then `push'` of the closed comparison,
then `push'` of internal-Hom postcomposition with the exceptional mate delta.
`ordinary_counit`, `exceptional_counit` and `closed_evaluation` derive their
counit/evaluation equations from the native mates correspondence. The
right-tensor convention includes the same braiding as the existing H.

The existing [H construction](../../SquareKit/ExceptionalInternalHom.lean)
defines H as the conjugate of PF. Mathlib's mate/conjugation pasting identities
therefore yield `hom_transport` for this actual map:

```text
q(H.hom) ; rho = lambda ; H'.hom.
```

`inv_transport` derives `q(H.inv) ; lambda = rho ; H'.inv` using the existing
H and H' inverse equations. It does not require either endpoint to be
invertible. `hom_conjugate` and `inv_conjugate` separately require the endpoint
inverse they use. Invertibility of the primitive left squares alone does not
imply invertibility of their mates.

`compatible_iff_pf_baseChange` identifies compatibility with the paper's
invertible PF-BC square: `s2⁻¹ ; PF' = q(PF) ; s1⁻¹`.
`leftSquare_inv` and `rightSquare_inv` expand those inverses into alpha and the
inverse tensor/pullback maps. The component isomorphism instances use only the
indicated primitive isomorphisms. This recovers the orientation in
[the paper derivation](exceptional-hom-motivic-transport.md#the-pf-compatibility-actually-used).

Both endpoints are covariant in the target and contravariant in the coefficient.
These laws follow from naturality of the supplied squares and tensor maps;
they require no PF assumption. Identity comparisons reduce to identities.
`compatible_comp` proves that pasting preserves the selected-PF obligation,
and `leftEndpoint_comp`/`rightEndpoint_comp` identify the pasted endpoint maps
with sequential transport. Thus applying `hom_transport` to the pasted data
compares the same maps as applying it twice.

For native braided lax-monoidal functors, `closed_ofMonoidal` identifies the
right-tensor mate with the usual left-tensor mate. For Cartesian braided
monoidal functors, `closed_eq_expComparison` recovers Mathlib's actual
`expComparison`. Its additional Cartesian assumptions stay in that recovery
theorem. The pre-existing `SquareKit.ClosedComparison.curry_compare` retains
its original binary-product-preservation assumptions and statement. Ordinary
Künneth and other native clients receive no exceptional assumptions. The general
H theorem retains independent source/target object and hom universes.

## Checked consumers and statement review

[Set-family transport](../../SquareKit/ExceptionalHomFamiliesTransport.lean)
uses the actual dependent sum/product adjunctions and the existing selected PF.
Boolean negation reindexes families and permutes dependent pairs. Its primitive
PF compatibility is proved before invoking `hom_transport`; `swap_hom_apply`
then describes the entire resulting function. The public
[consumer](../../Examples/ExceptionalHomTransport.lean) retains the unequal
Unit/Bool fibers and observes 23, 31 and 17 after swapping. Arbitrary coefficient
maps and target postcompositions are varied independently. The original
[17/23/31 observations, full recovery and `no_product_exceptional`
control](../../Examples/ExceptionalInternalHom.lean) remain unchanged.

The twice-swapped consumer uses `compatible_comp`, the general endpoint
composition theorem and the H transport theorem on pasted primitive data.
`swap_twice_agrees_identity` compares complete functions with the generic
identity endpoint after Boolean-involution recovery; `swap_twice_hom_recovery`
retains every original H value. Reindexing is not replaced by existential
information or a thin category.

The [rational-module consumer](../../Examples/ExceptionalHomModuleTransport.lean)
uses native `ModuleCat ℚ` tensor and closed structures. Constant families have
both a right adjoint given by a binary product and a left adjoint given by the
binary direct sum, represented by the same pair module. Native
`TensorProduct.prodRight` supplies PF. The ordinary and exceptional adjunctions,
PF naturality and swap compatibility are constructed explicitly. Generic
transport exchanges the two full linear restrictions; the map
`(x,y) ↦ 2x + 3y` has swapped observations `3x` and `2x` for every rational x.
The tensor unit is proved nonterminal by distinguishing zero from identity,
so this is a genuinely non-Cartesian tensor example.

The [closedness control](../../Examples/FixedPointClosedComparison.lean) uses
C2 as `SingleObj (Multiplicative (ZMod 2))`, its regular action, the native
closed structure on groupoid functors, and the categorical limit functor for
fixed points. The regular action has no fixed point. Identity and translation
are distinct fixed points of its internal Hom, yet collide under the actual
canonical `expComparison` into maps between the empty fixed-point sets.
`right_closed_not_iso` transfers this failure through the proved recovery of
the general right-tensor comparison. Product preservation and native braided
monoidality are supplied by the limit functor's right adjoint structure. No
unrelated function with matching endpoints substitutes for the comparison.

Statement review checks the coefficient direction, target direction, chosen PF,
actual conjugate defining H, and quantification over all objects and morphisms.
The consumers establish inhabited, nonthin and non-Cartesian positive inputs,
and a failure of canonical closed preservation. The full-function module and
set observations consume the generic theorem. These examples do not establish
universal author productivity or instantiate motivic categories.

## Validation and remaining programme

Focused Lean builds cover the new modules and their imports at unchanged
resource limits. All new modules are reachable from
[SquareApplications](../../SquareApplications.lean). Acceptance requires exact candidate identity,
an integrated build/proof audit and independent Standards/Spec review. The
coordinator records those results in the implementation review record; focused
checks alone are not acceptance evidence. No new axioms, admissions or raised resource limits are
part of the construction.

| Remaining contract | Ownership and boundary |
|---|---|
| Chosen higher T-H paths and coherent pasting under an actual higher correspondence interpretation | #555/#289. Ordinary equality and pasting here do not construct those paths. Delivered #703 (`93b789c7`) is a finite dependent-cell precursor, not a replacement for the full higher model. |
| Full mapping-space/spectrum transformations, adjoint/module coherence, higher interpretation and recovery | #555 with #289/#290/#235. Requires a separately selected concrete higher model and its construction; no homotopy-category quotient or finite-cell substitute is adopted. |
| Constructed motivic applicability with the original coefficient and scheme scope | #572 under #555. Delivered #573 (`857dcc45`) supplies the paper transport derivation, not a constructed Lean realization. Ordinary formal transport removes one prerequisite, not the geometric construction obligations. |
| Purity/twists, localization, duality and Betti benchmarks with exact hypotheses | #555/#572. Benchmark selection and construction remain required; no new realization is claimed here. |
| Frozen independent author trials | #604 with #235/#117 and the broader #555 assessment. Checked examples and proof reuse do not constitute author trials or measured productivity. |

These residuals remain assigned under the full programme. Their separate model
preflight and design must preserve the intended mathematics. This ordinary
milestone changes neither their scope nor their acceptance criteria.
