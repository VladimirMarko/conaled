import Applications.Matroid.FourPointTropicalLift
import Examples.MatroidTropical

/-! # The tropical center and three p-adic lifts -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointTropical
open Applications.Matroid Applications.Matroid.Coefficients
open FourPoint FourPoint.Tropical TropicalValue WithZero

/-- Over the binary field every element or its complement vanishes. -/
theorem binary_center :
    labelledEquiv none ∉ Set.range (mapStrong (ofValuation (1 : Valuation (ZMod 2) ℤᵐ⁰))) := by
  rw [lift_labelled, Liftable, radius, ite_eq_left (by rfl), ← residue_criterion]
  rintro ⟨x,hx,hy⟩
  have h : x = 0 ∨ x = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x
  rcases h with rfl | rfl
  · exact zero_ne_one ((map_zero _).symm.trans hx)
  · rw [sub_self, map_zero] at hy
    exact zero_ne_one hy

theorem ternary_center :
    labelledEquiv none ∈ Set.range (mapStrong (ofValuation (1 : Valuation (ZMod 3) ℤᵐ⁰))) := by
  rw [lift_labelled, Liftable, radius, ite_eq_left (by rfl), ← residue_criterion]
  exact ⟨2, by rw [Valuation.one_apply_def, ite_eq_right (by decide)],
    by rw [Valuation.one_apply_def, ite_eq_right (by decide)]⟩

def level : Set.Ioo (0 : ℤᵐ⁰) 1 := ⟨exp (-1), exp_pos, exp_lt_one_iff.mpr (by decide)⟩

theorem padic_arms (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    labelledEquiv (some (i,level)) ∈ Set.range (mapStrong (ofValuation (Rat.padicValuation p))) := by
  rw [lift_labelled, Liftable, radius, ite_eq_right level.property.2.ne]
  exact ⟨p, Rat.padicValuation_self p⟩

/-- The same radius is missing for a trivial valuation into the same target. -/
theorem missing_radius :
    Tropical.unlabelledEquiv (radius (some (0,level))) ∉
      Set.range (mapUnlabelled (ofValuation (1 : Valuation ℚ ℤᵐ⁰))) := by
  rw [lift_unlabelled, Liftable, radius, ite_eq_right level.property.2.ne]
  rintro ⟨x,hx⟩
  rw [Valuation.one_apply_def] at hx
  split at hx
  · exact level.property.1.ne hx
  · exact level.property.2.ne' hx

end Examples.MatroidFourPointTropical
