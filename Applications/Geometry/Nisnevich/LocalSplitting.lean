import SquareKit.EtaleNilLift
import Applications.Geometry.Nisnevich.CompletelyDecomposed
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.KrullDimension.Zero

/-! Nil thickening at generic points of irreducible components. These are
maximal points for generalization, not arbitrary closed points. -/
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
namespace AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false in
/-- Nonunits in the stalk at a generic component point are nilpotent. -/
lemma nilpotent_stalk_of_generic {X : Scheme.{u}}
    (x : X) (hx : closure {x} ∈ irreducibleComponents X)
    (a : X.presheaf.stalk x) (ha : ¬ IsUnit a) : IsNilpotent a := by
  wlog hX : ∃ R, X = Spec R generalizing X
  · obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
    let e := (asIso <| (X.affineCover.f i).stalkMap y).commRingCatIsoToRingEquiv
    have hy : closure {y} ∈ irreducibleComponents (X.affineCover.X i) := by
      rw [(X.affineCover.f i).isOpenEmbedding.closure_eq_preimage_closure_image, Set.image_singleton]
      exact preimage_mem_irreducibleComponents hx (X.affineCover.f i).isOpenEmbedding
        ⟨X.affineCover.f i y, subset_closure rfl, _, rfl⟩
    have hn := this y hy (e a) (fun h ↦ ha (by simpa using h.map e.symm)) ⟨_, rfl⟩
    simpa using hn.map e.symm
  obtain ⟨R, rfl⟩ := hX
  have hp : x.asIdeal ∈ minimalPrimes R := by
    rwa [← PrimeSpectrum.vanishingIdeal_singleton, PrimeSpectrum.vanishingIdeal_mem_minimalPrimes]
  let : Ring.KrullDimLE 0 ((Spec R).presheaf.stalk x) := by
    change Ring.KrullDimLE 0 ((Spec.structureSheaf R).presheaf.stalk x)
    exact
      Ring.KrullDimLE.of_isLocalization x.asIdeal hp ((Spec.structureSheaf R).presheaf.stalk x)
  exact Ring.KrullDimLE.isNilpotent_iff_mem_nonunits.mpr ha
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme
universe v w
variable {X : Scheme.{u}} (x : X) (hx : closure {x} ∈ irreducibleComponents X)

include hx in
/-- The residue quotient at a generic component point has nil kernel, without
assuming that the scheme is reduced or that this kernel is nilpotent. -/
lemma maximalIdeal_stalk_le_nilradical :
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≤ _root_.nilradical (X.presheaf.stalk x) := by
  intro a ha
  exact mem_nilradical.mpr (nilpotent_stalk_of_generic x hx a ha)

include hx in
/-- A finitely presented formally étale algebra's residue map lifts uniquely
through the full local ring at a generic component point. -/
theorem existsUnique_stalk_lift
    {R : Type v} {A : Type w} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra R (X.presheaf.stalk x)]
    [Algebra.FinitePresentation R A] [Algebra.FormallyEtale R A]
    (g : A →ₐ[R] (X.presheaf.stalk x) ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃! l : A →ₐ[R] X.presheaf.stalk x,
      (Ideal.Quotient.mkₐ R (IsLocalRing.maximalIdeal (X.presheaf.stalk x))).comp l = g :=
  Algebra.FormallyEtale.existsUnique_lift_nil _ (maximalIdeal_stalk_le_nilradical x hx) g
end AlgebraicGeometry.Scheme

open CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented map into a stalk descends, with its base equation,
to sections on an actual open neighborhood. -/
lemma exists_neighborhood_ringHom {X : Scheme.{u}} (x : X)
    {A : CommRingCat.{u}} (f : Γ(X, ⊤) ⟶ A) (hf : f.hom.FinitePresentation)
    (g : A ⟶ X.presheaf.stalk x)
    (hg : f ≫ g = X.presheaf.germ ⊤ x trivial) :
    ∃ (U : X.Opens) (hxU : x ∈ U) (a : A ⟶ Γ(X, U)),
      f ≫ a = X.presheaf.map (homOfLE le_top).op ∧
      g = a ≫ X.presheaf.germ U x hxU := by
  let D := (OpenNhds.inclusion x).op ⋙ X.presheaf
  let t : (Functor.const _).obj Γ(X, ⊤) ⟶ D :=
    { app := fun U ↦ X.presheaf.map (homOfLE le_top).op
      naturality := by
        intro U V i
        dsimp [D]
        rw [Category.id_comp, ← Functor.map_comp]
        rfl }
  have hcompat (U) : f ≫ g = t.app U ≫ (colimit.cocone D).ι.app U := by
    exact hg.trans (X.presheaf.germ_res (homOfLE le_top) x U.unop.2).symm
  obtain ⟨U, a, ha, hga⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    Γ(X, ⊤) D t f (colimit.cocone D) (colimit.isColimit D) hf g hcompat
  exact ⟨U.unop.1, U.unop.2, a, ha, hga⟩
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false in
/-- The descended ring map gives a scheme morphism over the affine base. -/
lemma exists_neighborhood_specMap {X : Scheme.{u}} (x : X)
    {A : CommRingCat.{u}} (f : Γ(X, ⊤) ⟶ A) (hf : f.hom.FinitePresentation)
    (g : A ⟶ X.presheaf.stalk x)
    (hg : f ≫ g = X.presheaf.germ ⊤ x trivial) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ s : U.toScheme ⟶ Spec A,
      s ≫ Spec.map f = U.ι ≫ X.toSpecΓ := by
  obtain ⟨U, hx, a, ha, _⟩ := exists_neighborhood_ringHom x f hf g hg
  refine ⟨U, hx, U.toScheme.toSpecΓ ≫ Spec.map (a ≫ U.topIso.inv), ?_⟩
  rw [Category.assoc, ← Spec.map_comp, ← Category.assoc, ha]
  rw [Scheme.toSpecΓ_naturality]
  congr 1
  congr 1
  simp
  rw [← X.presheaf.map_comp]
  congr 1
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false in
/-- A residue lift at a generic component point extends to a scheme morphism
on an open neighborhood, using nil lifting followed by finite presentation. -/
lemma exists_neighborhood_of_generic_residue {X : Scheme.{u}} (x : X)
    (hx : closure {x} ∈ irreducibleComponents X)
    {A : CommRingCat.{u}} (f : Γ(X, ⊤) ⟶ A) (hf : f.hom.Etale)
    (g : A ⟶ X.residueField x)
    (hg : f ≫ g = X.presheaf.germ ⊤ x trivial ≫ X.residue x) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ s : U.toScheme ⟶ Spec A,
      s ≫ Spec.map f = U.ι ≫ X.toSpecΓ := by
  let : Algebra Γ(X, ⊤) A := f.hom.toAlgebra
  let : Algebra Γ(X, ⊤) (X.presheaf.stalk x) :=
    (X.presheaf.germ ⊤ x trivial).hom.toAlgebra
  let : Algebra.Etale Γ(X, ⊤) A := hf
  let ga : A →ₐ[Γ(X, ⊤)]
      (X.presheaf.stalk x) ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    { g.hom with commutes' := fun r ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg) r }
  obtain ⟨l, hl, _⟩ := existsUnique_stalk_lift x hx ga
  have hfp : f.hom.FinitePresentation := by
    change Algebra.FinitePresentation Γ(X, ⊤) A
    infer_instance
  apply exists_neighborhood_specMap x f hfp (CommRingCat.ofHom l.toRingHom)
  ext r
  exact l.commutes r
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false in
/-- On affine schemes, a generic residue lift supplies an actual open section. -/
lemma exists_open_section_of_affine_generic_residue
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : Y ⟶ X) [Etale f]
    (x : X) (hx : closure {x} ∈ irreducibleComponents X)
    (g : Γ(Y, ⊤) ⟶ X.residueField x)
    (hg : f.appTop ≫ g = X.presheaf.germ ⊤ x trivial ≫ X.residue x) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ s : U.toScheme ⟶ Y, s ≫ f = U.ι := by
  have hf : f.appTop.hom.Etale := by
    exact HasRingHomProperty.appTop (P := @Etale) f (inferInstance : Etale f)
  obtain ⟨U, hxU, s, hs⟩ := exists_neighborhood_of_generic_residue x hx f.appTop hf g hg
  refine ⟨U, hxU, s ≫ Y.isoSpec.inv, ?_⟩
  apply (cancel_mono X.toSpecΓ).mp
  rw [Category.assoc, Scheme.toSpecΓ_naturality]
  simpa only [Category.assoc, ← Category.assoc Y.isoSpec.inv,
    Scheme.isoSpec_inv_toSpecΓ, Category.id_comp] using hs
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false in
/-- Residue-field splitting at a generic component point yields an open section. -/
lemma exists_open_section_of_affine_generic_point
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : Y ⟶ X) [Etale f]
    (y : Y) (hx : closure {f y} ∈ irreducibleComponents X)
    [IsIso (f.residueFieldMap y)] :
    ∃ (U : X.Opens), f y ∈ U ∧ ∃ s : U.toScheme ⟶ Y, s ≫ f = U.ι := by
  apply exists_open_section_of_affine_generic_residue f (f y) hx
    (Y.Γevaluation y ≫ inv (f.residueFieldMap y))
  rw [← Category.assoc, ← Γevaluation_naturality f y, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]
  rfl
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false in
/-- Affine neighborhoods extend a split generic residue point to an open immersion
carrying an actual section, without any finiteness assumption on the source. -/
lemma exists_openImmersion_section_of_generic_point
    {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    (y : Y) (hx : closure {f y} ∈ irreducibleComponents X)
    [IsIso (f.residueFieldMap y)] :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsOpenImmersion i ∧ f y ∈ Set.range i ∧
      ∃ s : Z ⟶ Y, s ≫ f = i := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f y)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).isOpen
  change X.Opens at U
  change Y.Opens at V
  let g := f.resLE U V hVU
  let z : V := ⟨y, hyV⟩
  have hgz : U.ι (g z) = f y := congrArg (fun k : V.toScheme ⟶ X ↦ k z) (f.resLE_comp_ι hVU)
  have hgeneric : closure {g z} ∈ irreducibleComponents U := by
    rw [U.ι.isOpenEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, hgz]
    exact preimage_mem_irreducibleComponents hx U.ι.isOpenEmbedding
      ⟨f y, subset_closure rfl, g z, hgz⟩
  have hcomp : IsIso ((g ≫ U.ι).residueFieldMap z) := by
    rw [Hom.residueFieldMap_congr (f.resLE_comp_ι hVU), residueFieldMap_comp]
    dsimp [z]
    infer_instance
  have : IsIso (g.residueFieldMap z) := by
    have : IsIso (U.ι.residueFieldMap (g z) ≫ g.residueFieldMap z) := by
      rwa [← residueFieldMap_comp]
    exact IsIso.of_isIso_comp_left (U.ι.residueFieldMap (g z)) (g.residueFieldMap z)
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  obtain ⟨W, hzW, s, hs⟩ := exists_open_section_of_affine_generic_point g z hgeneric
  refine ⟨W.toScheme, W.ι ≫ U.ι, inferInstance, ?_, s ≫ V.ι, ?_⟩
  · exact ⟨⟨g z, hzW⟩, hgz⟩
  · rw [Category.assoc, ← f.resLE_comp_ι hVU, ← Category.assoc, hs]
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme
/-- A split generic-component point has a Zariski open neighborhood section. -/
lemma exists_open_section_of_generic_point
    {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    (y : Y) (hx : closure {f y} ∈ irreducibleComponents X)
    [IsIso (f.residueFieldMap y)] :
    ∃ (U : X.Opens), f y ∈ U ∧ ∃ s : U.toScheme ⟶ Y, s ≫ f = U.ι := by
  obtain ⟨Z, i, hi, hx, s, hs⟩ := exists_openImmersion_section_of_generic_point f y hx
  let := hi
  let e := IsOpenImmersion.isoOfRangeEq i i.opensRange.ι (by simp)
  refine ⟨i.opensRange, hx, e.inv ≫ s, ?_⟩
  rw [Category.assoc, hs]
  exact IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Nisnevich
universe w
/-- Completely decomposed families give labelled sections near every generic
component point. The label is an original family member. -/
lemma CompletelyDecomposed.exists_open_section_of_generic
    {X : Scheme.{u}} {ι : Type w} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ X}
    (h : CompletelyDecomposed Y f) [∀ i, Etale (f i)]
    (x : X) (hx : closure {x} ∈ irreducibleComponents X) :
    ∃ (U : X.Opens), x ∈ U ∧ ∃ (i : ι) (s : U.toScheme ⟶ Y i), s ≫ f i = U.ι := by
  obtain ⟨i, y, rfl, hi⟩ := h x
  let := hi
  obtain ⟨U, hyU, s, hs⟩ := Scheme.exists_open_section_of_generic_point (f i) y hx
  exact ⟨U, hyU, i, s, hs⟩
end AlgebraicGeometry.Nisnevich
