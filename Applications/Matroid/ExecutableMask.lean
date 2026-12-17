import Applications.Matroid.ContractScan
import Applications.Matroid.ExecutableGreedy
import Applications.Matroid.GramContraction

/-! # Executable minimum-cost masks for spanning columns -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.ColumnReduction
open FieldPlucker Optimization Set
open scoped symmDiff
variable {k E : Type*} [Field k] [DecidableEq E] {r : ℕ}
  (v : E → Fin r → k) (w : E → ℤ) (xs : List E)

/-- Compute the Gram block off the negative labels from a covering list.
Repeated labels count once. Distinct parallel columns remain distinct. -/
def gramBlock : Fin r → Fin r → k :=
  let ys := xs.dedup.filter (fun e ↦ decide (0 ≤ w e))
  fun i j ↦ (ys.map (fun e ↦ v e i * v e j)).sum

variable [DecidableEq k]

/-- Scan the possibly singular Gram block, followed by columns in
stable order of absolute cost. Toggle the selected original labels. -/
def optimalMask : List E :=
  let changes := contractScan (Sum.elim (gramBlock v w xs) v) (List.finRange r)
    (Sorting.sortOn (fun i ↦ |w i|) xs)
  xs.dedup.filter (fun e ↦ decide ((w e < 0 ∧ e ∉ changes) ∨ (0 ≤ w e ∧ e ∈ changes)))

theorem optimalMask_nodup : (optimalMask v w xs).Nodup :=
  (List.nodup_dedup xs).filter _

variable [Fintype E] (hv : ∃ x, minor v x ≠ 0) (hc : ∀ e, e ∈ xs)

omit [DecidableEq k] in
include hc in
theorem gramBlock_eq : gramBlock v w xs = maskedGram v (negativeLabels w) := by
  funext i j
  unfold gramBlock
  rw [← List.sum_toFinset _ ((List.nodup_dedup xs).filter _)]
  have he : (xs.dedup.filter (fun e ↦ decide (0 ≤ w e))).toFinset =
      Finset.univ.filter (fun e ↦ 0 ≤ w e) := by ext; simp [hc]
  rw [he,Finset.sum_filter,maskedGram,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : w e < 0 <;> simp [negativeLabels,h,show 0 ≤ w e ↔ ¬ w e < 0 from not_lt.symm]

include hv hc

/-- The output agrees with the original abstract greedy scan of the
radical's coordinate matroid, including its choice among ties. -/
theorem optimalMask_eq :
    labels (optimalMask v w xs) =
      greedyMask (rowSpace v) w (Sorting.sortOn (fun i ↦ |w i|) xs) := by
  classical
  let ys := Sorting.sortOn (fun i ↦ |w i|) xs
  have he := contractScan_eq (gramAugment v (negativeLabels w))
    (gramAugment_full v _ hv) (coordinateMatroid_maskedRadical v _ hv)
    (List.finRange r) List.mem_finRange ys
  unfold optimalMask greedyMask
  rw [gramBlock_eq v w xs hc]
  ext e
  rw [Set.mem_symmDiff]
  change _ ↔ (_ ∧ e ∉ greedyScan _ _ ys) ∨ e ∈ greedyScan _ _ ys ∧ _
  rw [← he]
  simp [gramAugment,negativeLabels,hc,ys,not_lt,and_comm]
  exact decide_eq_true_iff

theorem optimalMask_minimizer :
    labels (optimalMask v w xs) ∈
      minimizers {T | NondegenerateOff (rowSpace v) T} (labelCost w) := by
  obtain ⟨hs,hperm⟩ := Sorting.sortOn_correct (fun i ↦ |w i|) xs
  rw [optimalMask_eq v w xs hv hc]
  exact greedyMask_minimizer _ _ _ hs (fun i ↦ hperm.mem_iff.mpr (hc i))

omit hv in
theorem optimalMask_odd (u : E → Fin r → ZMod 2) (hu : ∃ x, minor u x ≠ 0) :
    labels (optimalMask u w xs) ∈
      minimizers {T | Odd (avoidingCount (columnMatroid u hu) T)} (labelCost w) := by
  simp_rw [Binary.odd_avoidingCount_iff]
  exact optimalMask_minimizer u w xs hu hc

end Applications.Matroid.ColumnReduction
