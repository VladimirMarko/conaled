import Applications.Matroid.BicycleDimension
import Applications.Matroid.MaskedDistance

/-! # Nearest constraints with odd binary basis counts -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open Set Function Module FieldPlucker
open scoped symmDiff
variable {E : Type*} [Fintype E] {M : _root_.Matroid E}
  (hg : M.E = univ) (h : EvenIntersections M) (S T : Set E)
include hg h

theorem maskedRadical_empty_eq_bicycle :
    maskedRadical (circuitSpan M✶) ∅ = bicycleSpace M := by
  rw [maskedRadical_empty,← circuitSpan_dual (M := M✶) (by simpa using hg) h.dual,
    _root_.Matroid.dual_dual,inf_comm,bicycleSpace]

theorem least_avoiding_distance :
    IsLeast {n | ∃ T, (S ∆ T).ncard = n ∧ Odd (avoidingCount M T)}
      (finrank (ZMod 2) (maskedRadical (circuitSpan M✶) S)) := by
  simp_rw [odd_avoidingCount_iff_nondegenerateOff hg h]
  exact least_distance _ _

theorem bijective_iff_closest_avoiding :
    Bijective (readCoordinates (maskedRadical (circuitSpan M✶) S) (S ∆ T)) ↔
      Odd (avoidingCount M T) ∧ (S ∆ T).ncard = finrank (ZMod 2) (maskedRadical (circuitSpan M✶) S) := by
  rw [odd_avoidingCount_iff_nondegenerateOff hg h,bijective_read_iff_closest]

theorem least_containing_distance :
    IsLeast {n | ∃ T, (S ∆ T).ncard = n ∧ Odd (containingCount M T)}
      (finrank (ZMod 2) (maskedRadical (circuitSpan M) S)) := by
  simp_rw [containingCount_eq_dual hg]
  have hd := least_avoiding_distance (by simpa using hg) h.dual S
  rwa [_root_.Matroid.dual_dual] at hd

theorem bijective_iff_closest_containing :
    Bijective (readCoordinates (maskedRadical (circuitSpan M) S) (S ∆ T)) ↔
      Odd (containingCount M T) ∧ (S ∆ T).ncard = finrank (ZMod 2) (maskedRadical (circuitSpan M) S) := by
  rw [containingCount_eq_dual hg]
  have hd := bijective_iff_closest_avoiding (by simpa using hg) h.dual S T
  rwa [_root_.Matroid.dual_dual] at hd

end Applications.Matroid.Binary
