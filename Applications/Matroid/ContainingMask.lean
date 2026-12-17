import Applications.Matroid.BinaryOptimization
import Applications.Matroid.DependencyBlock
import Applications.Matroid.OddTrees

/-! # Executable minimum signed cost with an odd number of containing bases -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open FieldPlucker Optimization Set
open scoped symmDiff
variable {E : Type*} [DecidableEq E] {n : ℕ} (p : E ≃ Fin n)

namespace ColumnReduction
variable {k : Type*} [Field k] [DecidableEq k] {r : ℕ}
  (v : E → Fin r → k) (w : E → ℤ) (xs : List E)

private def blockOrder (r : ℕ) (xs : List E) : List (Fin r ⊕ E) :=
  (List.finRange r).map Sum.inl ++ xs.dedup.map Sum.inr

/-- Contract the symmetric block before scanning labels by absolute cost.
The enumeration p chooses storage locations. Only xs orders tied labels. -/
def optimalContainingMask : List E :=
  letI : DecidablePred (· ∈ negativeLabels w) := fun e ↦ inferInstanceAs (Decidable (w e < 0))
  let changes := contractScan (DependencyBlock.augment p v (negativeLabels w)) (blockOrder r xs)
    (Sorting.sortOn (fun i ↦ |w i|) xs)
  xs.dedup.filter (fun e ↦ decide ((w e < 0 ∧ e ∉ changes) ∨ (0 ≤ w e ∧ e ∈ changes)))

theorem optimalContainingMask_nodup : (optimalContainingMask p v w xs).Nodup :=
  (List.nodup_dedup xs).filter _

variable [Fintype E] (hv : ∃ b, minor v b ≠ 0) (hc : ∀ e, e ∈ xs)
include hv hc

theorem optimalContainingMask_eq :
    labels (optimalContainingMask p v w xs) =
      greedyMask (dependencySpace v) w (Sorting.sortOn (fun i ↦ |w i|) xs) := by
  classical
  let : DecidablePred (· ∈ negativeLabels w) := fun e ↦ inferInstanceAs (Decidable (w e < 0))
  let ys := Sorting.sortOn (fun i ↦ |w i|) xs
  have hi (i) : i ∈ blockOrder r xs := by cases i <;> simp [blockOrder,hc]
  have he := contractScan_eq _ (DependencyBlock.full p v (negativeLabels w) hv)
    (coordinateMatroid_dependencyRadical p v _ hv) _ hi ys
  unfold optimalContainingMask greedyMask
  ext e
  rw [Set.mem_symmDiff]
  change _ ↔ (_ ∧ e ∉ greedyScan _ _ ys) ∨ e ∈ greedyScan _ _ ys ∧ _
  rw [← he]
  simp [negativeLabels,hc,ys,not_lt,and_comm]
  exact decide_eq_true_iff

/-- Compare with the Gram solver given any spanning representation of
the dependency space, including its choice among tied solutions. -/
theorem optimalContainingMask_eq_dual {s : ℕ} (u : E → Fin s → k)
    (hu : ∃ b, minor u b ≠ 0) (hd : rowSpace u = dependencySpace v) :
    labels (optimalContainingMask p v w xs) = labels (optimalMask u w xs) := by
  rw [optimalContainingMask_eq p v w xs hv hc,optimalMask_eq u w xs hu hc,hd]

omit hv in
theorem optimalContainingMask_odd (u : E → Fin r → ZMod 2) (hu : ∃ b, minor u b ≠ 0) :
    labels (optimalContainingMask p u w xs) ∈
      minimizers {T | Odd (containingCount (columnMatroid u hu) T)} (labelCost w) := by
  obtain ⟨hs,hperm⟩ := Sorting.sortOn_correct (fun i ↦ |w i|) xs
  rw [optimalContainingMask_eq p u w xs hu hc,← Binary.circuitSpan_eq_kernel u hu]
  have h : Binary.EvenIntersections (columnMatroid u hu) :=
    Binary.native_even (StrongCoefficientMatroid.mk (maximalMinors u hu) (maximalMinors_strong u hu))
  exact Binary.greedy_containing (by simp [columnMatroid]) h w _ hs
    (fun i ↦ hperm.mem_iff.mpr (hc i))

end ColumnReduction

namespace Graphic
open ColumnReduction
variable {m : ℕ} (g : E → Fin (m+1) × Fin (m+1))

/-- Count each labelled tree containing S once. -/
noncomputable def containingTrees (S : Set E) : ℕ :=
  Nat.card {B // Tree g B ∧ S ⊆ B}

omit [DecidableEq E] in
theorem containingTrees_eq [Fintype E] (hg : Connected g univ) (S : Set E) :
    containingTrees g S = containingCount (graphicMatroid g hg) S := by
  unfold containingTrees containingCount
  simp_rw [isBase_iff_tree]

variable (w : E → ℤ) (xs : List E)

/-- Return none on a disconnected graph. -/
def oddContainingTreeMask : Option (List E) :=
  if (orderedBasis (incidence g) xs).length = m then some (optimalContainingMask p (incidence g) w xs)
  else none

variable (hc : ∀ e, e ∈ xs)
include hc

theorem oddContainingTreeMask_none :
    oddContainingTreeMask p g w xs = none ↔ ¬ Connected g univ := by
  simp [oddContainingTreeMask,rank_test g xs hc]

theorem oddContainingTreeMask_optimal [Fintype E] {ys : List E}
    (hy : oddContainingTreeMask p g w xs = some ys) :
    ys.Nodup ∧ labels ys ∈ minimizers {T | Odd (containingTrees g T)} (labelCost w) := by
  unfold oddContainingTreeMask at hy
  split at hy
  next h =>
    have hg := (rank_test g xs hc).mp h
    cases hy
    simp_rw [containingTrees_eq g hg]
    exact ⟨optimalContainingMask_nodup _ _ _ _,
      optimalContainingMask_odd p w xs hc _ ((connected_iff_full g).mp hg)⟩
  contradiction

end Graphic
end Applications.Matroid
