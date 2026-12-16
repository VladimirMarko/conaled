import Applications.Matroid.DeltaTwist
import Applications.Matroid.GreedyMask

/-! # Signed optimization on arbitrary finite delta-matroids -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set Optimization
open scoped symmDiff
variable {E : Type*} [Fintype E]

namespace IsDeltaMatroid
variable {F : Set E → Prop} (h : IsDeltaMatroid F) (w : E → ℤ)
local notation "N" => negativeLabels w

theorem minimizer_iff (T : Set E) :
    T ∈ minimizers {U | F U} (labelCost w) ↔ F T ∧
      ∃ B ∈ minimizers {B | (h.changeMatroid N).IsBase B} (labelCost (fun i ↦ |w i|)),
        B ⊆ N ∆ T ∧ ∀ i ∈ (N ∆ T) \ B, w i = 0 :=
  signed_minimizer_iff w (h.isChangeMatroid N).2.1 (h.exists_change_base N) T

theorem minimizer_iff_of_nonzero (hn : ∀ i, w i ≠ 0) (T : Set E) :
    T ∈ minimizers {U | F U} (labelCost w) ↔
      N ∆ T ∈ minimizers {B | (h.changeMatroid N).IsBase B} (labelCost (fun i ↦ |w i|)) :=
  signed_minimizer_iff_of_nonzero w (h.isChangeMatroid N).2.1 (h.exists_change_base N) hn T

/-- Scan in the supplied order using an independence test for the
minimum changes from the negative labels. -/
theorem greedy_minimizer [DecidablePred (h.changeMatroid (negativeLabels w)).Indep]
    (xs : List E) (hs : xs.Pairwise (fun i j ↦ |w i| ≤ |w j|)) (hc : ∀ i, i ∈ xs) :
    N ∆ greedyScan (h.changeMatroid N) ∅ xs ∈ minimizers {T | F T} (labelCost w) := by
  have hm := greedyScan_empty_minimum (M := h.changeMatroid N) (fun i ↦ |w i|) xs hs (fun i _ ↦ hc i)
  exact signed_minimizer_of_basis w (h.isChangeMatroid N).2.1 (h.exists_change_base N)
    ⟨hm.1,fun B hb ↦ hm.2 B hb⟩

end IsDeltaMatroid

namespace FieldPlucker
variable {k : Type*} [Field k]

theorem changeMatroid_eq_coordinateMatroid (W : Submodule k (E → k)) (S : Set E) :
    (nondegenerateOff_delta W).changeMatroid S = coordinateMatroid (maskedRadical W S) := by
  apply ((nondegenerateOff_delta W).isChangeMatroid S).unique
  exact ⟨(StrongCoefficientMatroid.native_ground _),feasible_basis_change W S,exists_basis_change W S⟩

end FieldPlucker
end Applications.Matroid
