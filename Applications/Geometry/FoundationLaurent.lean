import Applications.Geometry.LaurentPresentation
import Applications.Matroid.RescalingParameters

/-! # The strong realization band as a Laurent extension of the foundation -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.StrongFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization CategoryTheory
universe u
variable {E : Type u} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)

abbrev foundationBand := BandCat.of (Carrier hE hi c)
abbrev realizationBand := BandCat.of (UniversalIdyll hE hi)

/-- The generators are inverse exchange path weights at the universal point. -/
def presentation : LaurentBand.Presentation (foundationBand hE hi c) c.Nonroot
    (realizationBand hE hi) where
  base := inclusion hE hi c
  unit := parameterUnit hE hi c
  bijective B := (bandPointSplitting hE hi c (R := B)).bijective

variable {n : ℕ} (e : Fin n ≃ c.Nonroot)

local notation "T" => LaurentBand.presentation (foundationBand hE hi c) e
local notation "P" => presentation hE hi c

/-- Send the named Laurent variables to the universal parameters. -/
def laurentIso : LaurentBand.tower (foundationBand hE hi c) n ≅ realizationBand hE hi :=
  (T).iso P

theorem laurent_base :
    ((T).compare P).comp (T).base = inclusion hE hi c := (T).compare_base P

theorem laurent_unit (x : c.Nonroot) :
    ((T).compare P).onUnits ((T).unit x) = parameterUnit hE hi c x := (T).compare_unit P x

/-- Precomposing the foundation retraction with the isomorphism evaluates
all Laurent parameters at one. -/
theorem laurent_project :
    (project hE hi c).comp ((T).compare P) =
      ((T).split (foundationBand hE hi c)).symm (Hom.id _,fun _ ↦ 1) := by
  apply ((T).split (foundationBand hE hi c)).eq_symm_apply.mpr
  apply Prod.ext
  · change ((project hE hi c).comp ((T).compare P)).comp (T).base = Hom.id _
    rw [Hom.comp_assoc,laurent_base,project_inclusion]
  funext x
  change (project hE hi c).onUnits (((T).compare P).onUnits ((T).unit x)) = 1
  rw [laurent_unit,parameter_project]

theorem laurent_reorder {m : ℕ} (d : Fin m ≃ c.Nonroot) :
    LaurentBand.reorder (foundationBand hE hi c) e d ≪≫ laurentIso hE hi c d =
      laurentIso hE hi c e := by
  apply Iso.ext
  exact (T).compare_comp (LaurentBand.presentation _ d) P

end Applications.Matroid.StrongFoundation
