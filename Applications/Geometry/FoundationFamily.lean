import Applications.Geometry.FoundationProduct

/-! # The foundation and unit parameters of fixed-support families -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.StrongFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization CategoryTheory
open BandScheme BandScalarSheaf
universe u
variable {E : Type u} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)

/-- The affine realization space with an explicit ordered choice of coordinates. -/
def spaceIso {n : ℕ} (e : Fin n ≃ c.Nonroot) :
    space i (bases M) ≅ affine (LaurentBand.tower (foundationBand hE hi c) n) :=
  spec.mapIso (laurentIso hE hi c e).op

section
variable {n : ℕ} (e : Fin n ≃ c.Nonroot)
local notation "T" => LaurentBand.presentation (foundationBand hE hi c) e

theorem spaceIso_base :
    (spaceIso hE hi c e).hom ≫ specMap (T).base = toBase hE hi c := by
  exact (specMap_comp (T).base ((T).compare (presentation hE hi c))).symm.trans
    (congrArg specMap (laurent_base hE hi c e))

theorem spaceIso_torus :
    (spaceIso hE hi c e).hom ≫ specMap ((UnitTorus.homEquiv _).symm (T).unit) =
      toTorus hE hi c := by
  let f := (T).compare (presentation hE hi c)
  let t := (UnitTorus.homEquiv c.Nonroot).symm (T).unit
  have he : f.comp t = torusMap hE hi c := by
    apply (UnitTorus.homEquiv c.Nonroot).injective
    rw [UnitTorus.homEquiv_natural]
    unfold t torusMap
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact funext (laurent_unit hE hi c e)
  exact (specMap_comp t f).symm.trans (congrArg specMap he)

end

variable (S : BandSpace.Scheme.{u})

/-- A family with the chosen support amounts to a map to the foundation
space and an arbitrary global unit for every nonroot label. -/
def familySplitting :
    Classes (bases M) S.space.enrichment.sheaf ≃
      (S.space ⟶ baseSpace hE hi c) × (c.Nonroot → (S.space.enrichment.obj ⊤)ˣ) :=
  (classification hi S).symm.trans ((productEquiv hE hi c S.locallyAffine).trans
    (Equiv.prodCongr (Equiv.refl _) (UnitTorus.points _ S.locallyAffine)))

theorem family_values (g : S.space ⟶ space i (bases M)) :
    familySplitting hE hi c S (classification hi S g) =
      (g ≫ toBase hE hi c,UnitTorus.points _ S.locallyAffine (g ≫ toTorus hE hi c)) := by
  unfold familySplitting
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem family_normalized (g : S.space ⟶ baseSpace hE hi c) :
    familySplitting hE hi c S (classification hi S (g ≫ normalized hE hi c)) =
      (g,fun _ ↦ 1) := by
  rw [family_values,normalized_torus,Category.assoc,normalized_base,Category.comp_id]

variable {S} {T : BandSpace.Scheme.{u}}

theorem family_pullback (f : S.space ⟶ T.space)
    (a : Classes (bases M) T.space.enrichment.sheaf) :
    familySplitting hE hi c S (pullback (ScalarMap.ofSpaceMap f) a) =
      (f ≫ (familySplitting hE hi c T a).1,
        (f.toMap.app ⊤).onUnits ∘ (familySplitting hE hi c T a).2) := by
  obtain ⟨g,rfl⟩ := (classification hi T).surjective a
  rw [← classification_natural,family_values,family_values,Category.assoc,Category.assoc,
    UnitTorus.points_pullback _ S.locallyAffine T.locallyAffine]
  rfl

end Applications.Matroid.StrongFoundation
