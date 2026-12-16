import Applications.Matroid.BinaryOptimization
import Examples.MatroidWithdrawal
import Examples.MatroidBinaryDelta

/-! # Negative labels, unequal exchange costs and free extra changes -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidOptimization
open Applications.Matroid FieldPlucker Binary Optimization MatroidFieldDuality Set
open scoped symmDiff Matroid

def weights (i : Bool) : ℤ := if i then -1 else -3

theorem negative_start : negativeLabels weights = univ := by
  ext i
  cases i <;> simp [negativeLabels,weights]

local notation "W" => circuitSpan line.native✶

theorem two_basis_changes (i : Bool) :
    (coordinateMatroid (maskedRadical W (negativeLabels weights))).IsBase {i} := by
  have he : (univ : Set Bool) ∆ {!i} = {i} := by ext j; cases i <;> cases j <;> simp [mem_symmDiff]
  rw [negative_start,coordinateMatroid_isBase,← he,bijective_read_iff_closest,he,
    ← odd_avoidingCount_iff_nondegenerateOff line.native_ground (native_even line)]
  refine ⟨MatroidBinaryDelta.singleton_feasible _,?_⟩
  have hr : maskedRadical W univ = W := by
    ext
    rw [mem_maskedRadical,compl_univ,indicator_empty]
    exact and_iff_left (Submodule.zero_mem _)
  rw [hr,finrank_circuitSpan_dual (native_even line),MatroidMinorDistance.line_rank,ncard_singleton]

theorem unequal_costs :
    labelCost (fun i ↦ |weights i|) {true} < labelCost (fun i ↦ |weights i|) {false} := by
  simp [labelCost,weights]

/-- The cheaper change removes true and keeps the more negative label. -/
theorem greedy_result : greedyMask W weights [true,false] = {false} := by
  have h := greedy_avoiding line.native_ground (native_even line) weights [true,false]
    (by decide) (by intro i; cases i <;> decide)
  generalize greedyMask W weights [true,false] = T at h ⊢
  have hl : labelCost weights T ≤ labelCost weights {false} :=
    h.2 (show {false} ∈ {U | Odd (avoidingCount line.native U)} from
      MatroidBinaryDelta.singleton_feasible false)
  have hf : false ∈ T := by
    by_contra hn
    by_cases ht : true ∈ T <;> simp [labelCost,weights,hn,ht] at hl
  have ht : true ∉ T := by
    intro ht
    have he : T = univ := by ext i; cases i <;> simp [hf,ht]
    have ho : Odd (avoidingCount line.native T) := h.1
    rw [he,MatroidBicycleDimension.rank_drop.1] at ho
    exact (by decide : ¬ Odd (0 : ℕ)) ho
  ext i
  cases i <;> simp [hf,ht]

theorem dual_greedy :
    {false} ∈ minimizers {T | Odd (containingCount line.native✶ T)} (labelCost weights) := by
  have h := greedy_containing (by simp) (native_even line).dual
    weights [true,false] (by decide) (by intro i; cases i <;> decide)
  rwa [greedy_result] at h

theorem optimal_basis :
    {true} ∈ minimizers {B | (coordinateMatroid (maskedRadical W univ)).IsBase B}
      (labelCost (fun i ↦ |weights i|)) := by
  have h := greedyMask_minimizer W weights [true,false] (by decide)
    (by intro i; cases i <;> decide)
  have hn : ∀ i, weights i ≠ 0 := by intro i; cases i <;> decide
  have he : (univ : Set Bool) ∆ {false} = {true} := by ext i; cases i <;> simp [mem_symmDiff]
  rwa [greedy_result,minimizer_iff_of_nonzero W weights hn,negative_start,he] at h

theorem dual_certificate :
    ∃ B ∈ minimizers {B | (coordinateMatroid (maskedRadical W univ)).IsBase B}
      (labelCost (fun i ↦ |weights i|)), B ⊆ univ ∆ {false} ∧
      ∀ i ∈ (univ ∆ {false}) \ B, weights i = 0 := by
  have he := (containing_minimizer_iff (by simp) (native_even line).dual weights {false}).mp dual_greedy
  rw [negative_start] at he
  exact he.2

open MatroidWithdrawal in
/-- Two extra zero-weight changes are optimal on the binary triple.
One alone would be infeasible. -/
theorem free_changes :
    {0,1} ∈ minimizers {T | Odd (avoidingCount triple.native T)} (labelCost (fun _ ↦ 0)) ∧
    ¬ (coordinateMatroid (maskedRadical (circuitSpan triple.native✶) ∅)).IsBase {0,1} ∧
    ¬ Odd (avoidingCount triple.native {0}) := by
  refine ⟨?_,?_,triple_counts.2.1⟩
  · rw [avoiding_minimizer_iff triple.native_ground (native_even triple)]
    have hn : negativeLabels (fun _ : Fin 3 ↦ 0) = ∅ := by ext; simp [negativeLabels]
    rw [hn]
    have he := exists_basis_change (circuitSpan triple.native✶) ∅ ∅
      ((odd_avoidingCount_iff_nondegenerateOff triple.native_ground (native_even triple) ∅).mp
        triple_counts.1)
    obtain ⟨B,hb,hs⟩ := he
    have hB : B = ∅ := by simpa [symmDiff_self] using hs
    subst B
    refine ⟨triple_counts.2.2,∅,⟨hb,?_⟩,empty_subset _,by simp⟩
    intro U _
    change labelCost (fun _ ↦ |(0 : ℤ)|) (∅ : Set (Fin 3)) ≤ labelCost (fun _ ↦ |(0 : ℤ)|) U
    simp [labelCost]
  intro hb
  have hd := ncard_of_bijective_read ((coordinateMatroid_isBase _ _).mp hb)
  have hz := (odd_avoidingCount_iff_nondegenerateOff triple.native_ground (native_even triple) ∅).mp
    triple_counts.1
  rw [(nondegenerateOff_iff_finrank_zero _ _).mp hz,ncard_pair (by decide)] at hd
  contradiction

end Examples.MatroidOptimization
