import Applications.Matroid.BinaryDistance
import Applications.Matroid.GreedyMask

/-! # Signed optimization of odd basis count constraints -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open Set FieldPlucker Optimization
open scoped symmDiff
variable {E : Type*} [Fintype E] {M : _root_.Matroid E}
  (hg : M.E = univ) (h : EvenIntersections M) (w : E → ℤ)
local notation "N" => negativeLabels w
include hg h

theorem odd_containingCount_iff_nondegenerateOff (T : Set E) :
    Odd (containingCount M T) ↔ NondegenerateOff (circuitSpan M) T := by
  rw [containingCount_eq_dual hg,odd_avoidingCount_iff_nondegenerateOff (by simpa using hg) h.dual,
    _root_.Matroid.dual_dual]

theorem avoiding_minimizer_iff (T : Set E) :
    T ∈ minimizers {U | Odd (avoidingCount M U)} (labelCost w) ↔ Odd (avoidingCount M T) ∧
      ∃ B ∈ minimizers {B | (coordinateMatroid (maskedRadical (circuitSpan M✶) N)).IsBase B}
        (labelCost (fun i ↦ |w i|)), B ⊆ N ∆ T ∧ ∀ i ∈ (N ∆ T) \ B, w i = 0 := by
  simp_rw [odd_avoidingCount_iff_nondegenerateOff hg h]
  exact minimizer_iff _ _ _

theorem containing_minimizer_iff (T : Set E) :
    T ∈ minimizers {U | Odd (containingCount M U)} (labelCost w) ↔ Odd (containingCount M T) ∧
      ∃ B ∈ minimizers {B | (coordinateMatroid (maskedRadical (circuitSpan M) N)).IsBase B}
        (labelCost (fun i ↦ |w i|)), B ⊆ N ∆ T ∧ ∀ i ∈ (N ∆ T) \ B, w i = 0 := by
  simp_rw [odd_containingCount_iff_nondegenerateOff hg h]
  exact minimizer_iff _ _ _

variable (xs : List E) (hs : xs.Pairwise (fun i j ↦ |w i| ≤ |w j|)) (hc : ∀ i, i ∈ xs)
include hs hc

theorem greedy_avoiding :
    greedyMask (circuitSpan M✶) w xs ∈ minimizers {T | Odd (avoidingCount M T)} (labelCost w) := by
  simp_rw [odd_avoidingCount_iff_nondegenerateOff hg h]
  exact greedyMask_minimizer _ _ _ hs hc

theorem greedy_containing :
    greedyMask (circuitSpan M) w xs ∈ minimizers {T | Odd (containingCount M T)} (labelCost w) := by
  simp_rw [odd_containingCount_iff_nondegenerateOff hg h]
  exact greedyMask_minimizer _ _ _ hs hc

end Applications.Matroid.Binary
