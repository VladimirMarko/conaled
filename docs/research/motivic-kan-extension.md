# Ordinary geometric Kan extension

This implements the M0K construction in [#779](https://github.com/VladimirMarko/conaled/issues/779),
the successor to [M0](motivic-interval.md) under
[#555](https://github.com/VladimirMarko/conaled/issues/555). For every scheme map
`f : T ⟶ S`, the full smooth finite-presentation functor
`b_f : SmoothSite S ⥤ SmoothSite T` induces restriction
`R_f : sPSh(T) ⥤ sPSh(S)` and a constructed ordinary left adjoint
`L_f = Lan(b_f.op) : sPSh(S) ⥤ sPSh(T)`.

These functors act on raw simplicial presheaves. No Nisnevich or A¹ localization,
derived Kan extension, SH instance or full higher foundation is claimed.
Restriction has the direction displayed above; it is not named motivic inverse
image. The [accepted construction plan](motivic-construction-plan.md) records
the primary motivic sources and the later construction boundaries.

## Construction and universes

[SquareKit.SimplicialPresheafKan](../../SquareKit/SimplicialPresheafKan.lean)
constructs ordinary extension for `L : C ⥤ D`, with `C D : Type a`, hom level
`b`, and independently free coefficient level `v`. Its values are
`SSet.{max a b v}`. The fiber diagram at `Y : Dᵒᵖ` is exactly
`CostructuredArrow.proj L.op Y ⋙ F`. `fiber_colimit_exists` establishes its
colimit from native instances, and `pointwiseIso` identifies the evaluated left
adjoint with that colimit. Callers supply no `HasLeftKanExtension` assumption.

`left`, `restrict`, `adjunction`, `unit`, `desc`, `unit_desc` and `hom_ext`
expose the constructed universal property without making geometric clients
reconstruct its colimits. The implementation uses the pinned Mathlib
[Kan adjunction construction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/KanExtension/Adjunction.lean)
and [Kan uniqueness and composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/KanExtension/Basic.lean).

`reprIso` proves `L_!(yX) ≅ y(LX)` and `reprIso_naturality` covers every
index morphism. The lifted Yoneda unit is proved universal at M0's exact
`uliftYoneda.{max a v}` lift. Native preservation by the constant-simplicial
functor then supplies the simplicial representable extension. This avoids
identifying distinct ULift presentations merely because their resulting value
universes agree.

For `SmoothSite S`, the actual object and hom levels are `u+1` and `u`.
[MotivicKan](../../Applications/Geometry/MotivicKan.lean) therefore uses
`SSet.{max (u+1) v}` with free `v`. The site still contains all smooth finitely
presented objects and all morphisms over S. There is no resizing, smallness of
`Scheme.{u}` in u, affine restriction, finite skeleton or smaller-presentation
assumption.

## Coherence and native geometry

[KanCoherence](../../SquareKit/SimplicialPresheafKanCoherence.lean) constructs
the identity and composition isomorphisms from their Kan units. Their naturality,
both unit equations and the triple equation follow by the map-out universal
property. `indexMap` transports along transformations of index functors;
identity, composition, presheaf naturality and both whiskering equations are
proved. `indexNatIso` is consequently an isomorphism for an index isomorphism.

The geometric `idIso`, `compIso` and `congrIso` use M0's actual
`baseChangeId`, `baseChangeComp` and `baseChangeCongr`. `unit_left`,
`unit_right` and `triple` combine the generic Kan laws with M0's proved pullback
coherence. In particular, the triple equation retains reassociation of base
morphisms rather than identifying chosen pullbacks definitionally.

`intervalIso` recovers the native relative affine line after base change.
`productIso` recovers the product representable using `productBaseChangeIso`.
For arbitrary X, `contraction` is the actual map of M0's
`geometricContraction` under `L_f`, followed by the recovered codomain
isomorphism. `parameterIso` constructs the corresponding domain isomorphism
using two geometric product models and their represented comparisons.
`contraction_recovery` proves equality of whole natural transformations:

```text
L_f(y(X × A¹) × I_S)  -- L_f(contraction) -->  L_f(y(X × A¹))
       | parameterIso                              | productIso
       v                                           v
y(b_f X × A¹) × I_T  -- native contraction --> y(b_f X × A¹)
```

`contraction_sections` observes this map on Kan-unit generators as
`(x,a,t) ↦ (b_f x, f* a * f* t)` at every test scheme and simplicial degree.
`lift_baseChange` and `productMap_lift` connect the calculation to native
scheme pairing and global-section pullback. The whole-transformation proof
uses Kan uniqueness after checking those generators. The endpoint-one,
endpoint-zero and fixed-zero equations are also transported by the actual
left adjoint. Neither X nor the test object needs to be affine. These product
comparisons concern geometric representables; the construction asserts no
preservation of arbitrary products by Lan.

## Nonrepresentable client and statement review

`coprodIso` transports any two presheaves' coproduct using colimit preservation
from the constructed adjunction. `inl_coprodIso`, `inr_coprodIso`,
`coprodDesc_inl`, `coprodDesc_inr` and `coprod_hom_ext` establish the injections
and the full map-out property.

[Examples.SimplicialPresheafKan](../../Examples/SimplicialPresheafKan.lean)
proves that the coproduct of two copies of a representable is not representable
when the index category has an initial object. Every representable has a unique
point at that object, whereas two constant Boolean observations distinguish
the coproduct injections. `transportedDouble_not_representable` carries this
consumer through arbitrary index functors with an initial target category.
A concrete instance uses the nonidentity constant-Bool functor on the full
category of types. Thus the consumer is not merely another representable
transport test.

[Examples.MotivicKan](../../Examples/MotivicKan.lean) checks actual pointwise
colimit existence and recovery, the generic whole contraction and section
formula, real-to-complex interval and contraction recovery, arbitrary-base
triple coherence, empty-base identity recovery, and coproduct map extension.
The real-to-complex map is the same native `Spec C ⟶ Spec R` from M0.
All these clients retain an independent coefficient universe.

Statement review checked the direction of restriction, the actual fiber
diagram, absence of caller Kan assumptions, exact Yoneda lift, quantification
over all site morphisms, and the distinction between geometric-product
recovery and arbitrary product preservation. The nonrepresentability proof
rejects a plausible weakening to representable-only transport. The initial
universe probes and subsequent focused builds used unchanged numerical limits;
component proofs and explicit universe arguments resolved elaboration failures.
The external review packet preserves the genuine pre-edit baseline, checked
probes and capture chronology. Exact integrated build, exhaustive proof audit
and independent Standards/Spec review belong to the enclosing acceptance loop;
focused builds do not replace them.

## Retained full #555 programme

M0K discharges the ordinary construction specified in #779. The original
[ordinary exceptional-Hom transport](ordinary-exceptional-hom-transport.md)
retains its native K/H and module assumptions. The following work remains owned
by #555:

| Boundary | Required construction |
|---|---|
| M1 | [Native Nisnevich covers and smooth-site base change](nisnevich-covers.md) are constructed with quadratic and residue-condition controls. General distinguished squares, reduced-complement base change, ordinary sheaf excision, splitting sequences and qcqs square-topology comparison remain. |
| H0 and M2 | Concrete full higher mapping semantics, higher colimits/accessibility, actual homotopical Nisnevich/A¹ localization and its mapping-space universal property. |
| M3 | Pointed stabilization, sphere inversion/spectra, stable mapping spectra, symmetric monoidal closed structure and universe recovery. |
| M4–M5 | Constructed indexed adjoints and monoidal/module coherence, smooth and proper BC/PF; exceptional operations from compactification with independence/coherence, purity/Thom twists and gluing/localization over the original separated finite-type maps. |
| H1 | Full higher correspondence action, chosen canonical T/H paths, sequential-versus-pasted comparisons, counit/evaluation/PF/closed-comparison paths, all-dimensional coherence and recovery of the ordinary map and inverse-H squares. |
| M6 and trials | Source-hypothesized constructible biduality and Betti comparisons; frozen independent author trials under #604/#235/#117. Arbitrary-coefficient K/H does not imply arbitrary biduality. |

The target remains SH(Y), with sphere unit and arbitrary motivic spectra, for
every separated finite-type real scheme and its complex base change. Rational,
additive, finite, groupoid or homotopy-category substitutes do not complete this
scope. Descending the ordinary functors through localization remains a separate
construction. Completing M0K neither adopts a full higher architecture nor
closes #555.
