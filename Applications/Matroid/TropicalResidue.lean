import Applications.Matroid.TropicalValuation
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Residue classes of units whose complements are units -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.TropicalValue
open IsLocalRing
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem residue_ne_zero (x : v.valuationSubring) :
    residue v.valuationSubring x ≠ 0 ↔ v x.val = 1 := by
  rw [ne_eq, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm ((v.mem_valuationSubring_iff _).mp x.property) h, fun h ↦ h.ge⟩

theorem residue_ne_one (x : v.valuationSubring) :
    residue v.valuationSubring x ≠ 1 ↔ v (1 - x.val) = 1 := by
  have h := residue_ne_zero v (1 - x)
  rw [map_sub, map_one, sub_ne_zero, ne_comm] at h
  exact h

/-- The residue field has a third element precisely when some element and its
complement both have value one. -/
theorem residue_criterion :
    (∃ x : K, v x = 1 ∧ v (1 - x) = 1) ↔
      ∃ y : ResidueField v.valuationSubring, y ≠ 0 ∧ y ≠ 1 := by
  constructor
  · rintro ⟨x,hx,hy⟩
    let a : v.valuationSubring := ⟨x,(v.mem_valuationSubring_iff _).mpr hx.le⟩
    exact ⟨_, (residue_ne_zero v a).mpr hx, (residue_ne_one v a).mpr hy⟩
  · rintro ⟨y,hy,hy'⟩
    obtain ⟨x,rfl⟩ := residue_surjective y
    exact ⟨x.val, (residue_ne_zero v x).mp hy, (residue_ne_one v x).mp hy'⟩

end Applications.Matroid.Coefficients.TropicalValue
