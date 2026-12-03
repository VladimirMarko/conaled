# Relative affine-line interval and enriched representables

This implements the M0 boundary of [#777](https://github.com/VladimirMarko/conaled/issues/777)
under [#555](https://github.com/VladimirMarko/conaled/issues/555).
It constructs the full smooth finite-presentation indexing category, coherent
geometric pullback, raw enriched representable evaluation, and the relative
algebraic interval with a product contraction. The
[construction plan](motivic-construction-plan.md) retains the subsequent
localization, stable and exceptional-operation requirements.

The geometric interval follows the affine-line interval of
[Morel–Voevodsky, §§2.3 and 3.1–3.2](https://www.math.ias.edu/vladimir/sites/math.ias.edu.vladimir/files/A1_homotopy_with_Morel_published.pdf).
The full smooth finitely presented indexing category agrees with the scope
recorded from [Hoyois, §§3.2–3.4 and 6.1–6.2](https://hoyois.app.uni-regensburg.de/papers/equivariant.pdf)
in the accepted plan. This implementation uses raw simplicial presheaves:
its parameter `I_S` is an algebraic interval, and its mapping objects are
simplicial sets without a Kan assumption. It establishes no Nisnevich descent,
A¹ localization, derived mapping space, stabilization or SH instance.

## Constructed interfaces

| Module | Public construction and checked contract |
|---|---|
| [SmoothSite](../../Applications/Geometry/SmoothSite.lean) | `smoothFP = Smooth ∧ QuasiCompact ∧ QuasiSeparated`; `SmoothSite S = smoothFP.Over ⊤ S`. All S-morphisms are retained. Smoothness supplies local finite presentation. Closure under identity, composition and arbitrary base change is derived from native instances. |
| [SmoothSite](../../Applications/Geometry/SmoothSite.lean) | `baseChange`, `baseChangeId`, `baseChangeComp`, `baseChangeCongr`; both unit diagrams and the triple diagram, including reassociation, are proved by pullback projections. |
| [SimplicialPresheaf](../../SquareKit/SimplicialPresheaf.lean) | `PSh`, `repr`, fully faithful `reprFunctor`, native `mapping`, `yonedaIso`, and `evaluate_pre`/`evaluate_post`. Evaluation is an isomorphism of whole simplicial sets, hence respects every face and degeneracy. |
| [SimplicialPresheaf](../../SquareKit/SimplicialPresheaf.lean) | Native end `direct`, `comparison`, `directYoneda`, `comparison_comp`, arbitrary `constantIso`/`constantDirectIso`, and nondegenerate `edge`/`directEdge`. |
| [RelativeAffineLine](../../Applications/Geometry/RelativeAffineLine.lean) | Native `Line`, `ofSection`, `sectionEquiv`, zero/one, `multiply`, section observations, arbitrary-base compatibility, `baseChangeIso`, `productObject`, `productFunctor`, and `productBaseChangeIso`. |
| [MotivicInterval](../../Applications/Geometry/MotivicInterval.lean) | Represented `I`, `pointEquiv`, natural zero/one/multiplication, both unit and zero laws, associativity and commutativity; `productIso` recovers the actual geometric product representable. |
| [MotivicInterval](../../Applications/Geometry/MotivicInterval.lean) | `geometricContraction`, its endpoint and fixed-zero equations, `geometricContraction_sections`, `geometricContraction_scheme_sections`, and `geometricContraction_baseChange_sections`. |

`Line S` is Mathlib's `AffineSpace PUnit S`. The one-coordinate equivalence is
proved from `AffineSpace.homOfVector`, `hom_ext` and the global-section coordinate
formula. Multiplication is a scheme map from the native fiber product, constructed
by multiplying its two pulled-back coordinates. No interval law is a record field.

For a general `X : SmoothSite S`, the product model is the native affine line
`Line X.left` with structure map `projection X.left ≫ X.hom`.
`product_square` proves that this is `X ×_S Line S`, with its actual universal
property. `productIso X` identifies its discrete representable with `yX ⊗ I_S`.
The contraction is transported through that proved isomorphism. On every test
object and every simplicial degree it sends `(x,a,t)` to `(x,a*t)`.
Neither X nor the test object needs an affine presentation.

The arbitrary-base comparison `productBaseChangeIso` is constructed by pasting
native pullback squares. Its identity and composition equations use the same
`baseChangeId` and `baseChangeComp` as the full site. Their triple coherence is
`baseChange_triple`, rather than definitional equality of chosen pullbacks.
`productContraction_baseChange` proves naturality of the native multiplication;
`geometricContraction_baseChange_sections` checks the corresponding represented
contraction on pulled-back section observations. `map_id`, `map_comp`,
`pairMap_id` and `pairMap_comp` retain identity and composition for these maps.
`representedProductBaseChange` transports the geometric comparison through
fully faithful discrete Yoneda. This is representable transport, not a functor
on all simplicial presheaves purporting to be motivic inverse image.

## Universes and the mapping-presentation decision

The first probes elaborated independent object, hom and coefficient levels before
these interfaces were extended. For `C : Type a` with `Category.{b} C`, values
and enriched mapping objects use `SSet.{max a b v}`. `repr` explicitly uses
`uliftYoneda.{max a v}`. `Scheme.{u}` and `SmoothSite S` have object level `u+1`
and hom level `u`; the geometric `Presheaf.{u,v} S` therefore takes values in
`SSet.{max (u+1) v}`. The coefficient parameter remains free. No smallness of
`Scheme.{u}` in u, universe resizing, finite choice of schemes, or essential
smallness theorem is assumed.

Both implementations were checked on the same full theorem `Map(yX,F) ≅ F(X)`.
The chosen internal `mapping` is the native simplicial-object `functorHom` after
currying, because its degreewise parameterized natural transformations expose
Yoneda evaluation directly. The competing native enriched end is also constructed;
`comparison` is an isomorphism with inverse, and `comparison_comp` preserves
composition. Both routes recover arbitrary constant K and retain the nondegenerate
edge of K = Δ[1]. This decision hides currying and ends from geometric clients.
It selects no complete higher foundation and establishes no general productivity
advantage. Accessibility and universe-enlargement recovery remain prerequisites
for the later localization construction.

## Statement review and public consumers

[Examples.SimplicialPresheaf](../../Examples/SimplicialPresheaf.lean) checks
arbitrary coefficient simplices, every simplicial operator, and the nondegenerate
edge through each mapping construction. These are positive-degree tests on
non-discrete coefficients, rather than tests only on discrete representables.

[Examples.MotivicInterval](../../Examples/MotivicInterval.lean) uses the public
geometric contraction with generic X and test Y in the full site. Its
`complexBase` is the native scheme map induced by `Complex.ofRealHom`.
`complexMultiplication` and `complexProductContraction` specialize the same
arbitrary-base constructors, including a generic real smooth finitely presented X.
They assume no exceptional operations or localization laws.

Over `Spec R` for a nontrivial ring, coordinate evaluation separates zero and
one. Cancelling an allegedly invertible projection would equate those sections,
so `spec_projection_not_isIso` rejects that claim. The real example transfers
the rejection through the proved fully faithful `reprFunctor`, using reflection
of isomorphisms. Empty bases are separately retained: their projection is an
isomorphism and the same interval contraction exists. No endpoint-distinctness
claim is imposed on an empty base. No simplicial Δ[1] homotopy between the
algebraic endpoints is asserted.

Statement review checked the unrestricted base-map quantifiers, all S-morphisms,
the global qc/qs conditions on represented objects, independent coefficient
universes, the actual coordinate multiplication, both inverse laws of the
mapping comparison, and the direction of each geometric comparison. Global
finite presentation is not inferred from smoothness alone. The elementary line
and section constructions apply over arbitrary native schemes; representable
site consumers require membership in the full smooth finite-presentation site.

Focused checks compile both public example modules and their dependencies at
unchanged resource limits. The external review packet retains the pre-edit
baseline, checked probes, logs and immutable candidate receipts. Integrated
build/proof audit and independent Standards/Spec review are coordinated by the
parent implementation loop; focused builds alone are not acceptance evidence.

## Retained parent programme

The [ordinary transport milestone](ordinary-exceptional-hom-transport.md) remains
published under its native K/H and module assumptions. This construction changes
none of those assumptions. The following scope stays owned by #555:

| Next boundary | Required construction |
|---|---|
| M0K, immediate successor | Actual pointwise left Kan extension along `b_f.op`, at the checked levels, its adjunction to restriction, natural representable recovery, unit/composition/triple coherence, and a nonrepresentable coproduct consumer. A caller-supplied `HasLeftKanExtension` is insufficient. |
| M1 | Native Nisnevich covers or distinguished squares, closure and presentation comparison, with positive and residue-condition rejection cases. |
| H0 and M2 | Concrete full higher mapping semantics, higher colimits/accessibility, actual homotopical Nisnevich/A¹ localization and its universal property on mapping spaces. Raw simplicial enrichment is only a precursor. |
| M3 | Pointed stabilization, sphere inversion/spectra, stable mapping spectra, and symmetric monoidal closed structure with universe recovery. |
| M4–M5 | Constructed indexed adjoints, monoidal/module coherence, smooth and proper BC/PF; exceptional operations from compactification with independence/coherence, purity/Thom twists and gluing/localization over the original separated finite-type maps. |
| H1 | Full higher correspondence action, chosen canonical T/H paths, sequential-versus-pasted higher comparisons, counit/evaluation/PF/closed-comparison paths, all-dimensional coherence, and recovery of the ordinary map and inverse-H squares. |
| M6 and trials | Source-hypothesized constructible biduality and Betti comparisons; frozen independent author trials under #604/#235/#117. Arbitrary-coefficient K/H does not imply arbitrary biduality. |

The original target remains SH(Y), with sphere unit and arbitrary motivic spectra,
for every separated finite-type real scheme and its complex base change.
Rational, additive, finite, groupoid or homotopy-category substitutes do not close
these requirements. M0K's restriction goes from presheaves on T to presheaves on
S; its left adjoint goes in the geometric direction. Neither has yet descended
through motivic localization. No new substantive higher architecture is adopted
by this M0 implementation.
