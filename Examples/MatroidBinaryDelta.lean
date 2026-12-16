import Applications.Matroid.BinaryDelta
import Examples.MatroidBicycleDimension

/-! # Forced single and double toggles in binary delta-matroids -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidBinaryDelta
open Applications.Matroid Binary FieldPlucker MatroidFieldDuality MatroidBicycleDimension Set
open scoped symmDiff

theorem singleton_feasible (i : Bool) : Odd (avoidingCount line.native {i}) := by
  change Odd (avoidingCount (columnMatroid copies spanning) _)
  rw [odd_avoidingCount_iff,← det_maskedGram_ne_zero_iff copies _ spanning,Matrix.det_fin_one]
  cases i <;> simp [maskedGram,Matrix.mul_apply,copies]

theorem empty_infeasible : ¬ Odd (avoidingCount line.native ∅) := by
  intro h
  have hl := (least_odd_avoidingCount line.native_ground (native_even line)).2 ⟨∅,rfl,h⟩
  rw [MatroidBicycle.line_bicycle.1,rowSpace_finrank copies spanning,ncard_empty] at hl
  contradiction

/-- Going from one forbidden parallel label to the other, removing
the first label alone would leave the infeasible empty set. -/
theorem forced_double :
    ∃ f ∈ ({true} : Set Bool) ∆ {false}, f ≠ true ∧
      Odd (avoidingCount line.native ({true} ∆ {true,f})) := by
  obtain ⟨f,hf,ho⟩ := (avoiding_delta line.native_ground (native_even line)).2
    (singleton_feasible true) (singleton_feasible false) true (by simp [mem_symmDiff])
  refine ⟨f,hf,?_,ho⟩
  rintro rfl
  exact empty_infeasible (by simpa using ho)

/-- Forbidding a loop preserves the count. Only the
single toggle is available in this symmetric difference. -/
theorem forced_single :
    let M := MatroidBicycle.system.native
    ∃ f ∈ (∅ : Set (Fin 4)) ∆ {3}, f = 3 ∧ Odd (avoidingCount M (∅ ∆ {3,f})) := by
  have ho (S : Set (Fin 4)) (hs : S = ∅ ∨ S = {3}) :
      Odd (avoidingCount MatroidBicycle.system.native S) := by
    change Odd (avoidingCount (columnMatroid MatroidBicycle.triangle MatroidBicycle.full) S)
    rw [odd_avoidingCount_iff,← det_maskedGram_ne_zero_iff _ _ MatroidBicycle.full,
      Matrix.det_fin_two]
    rcases hs with rfl | rfl <;>
      simp [maskedGram,Matrix.mul_apply,MatroidBicycle.triangle,Fin.sum_univ_succ] <;> decide
  obtain ⟨f,hf,ht⟩ := (avoiding_delta MatroidBicycle.system.native_ground
    (native_even MatroidBicycle.system)).2 (ho ∅ (.inl rfl)) (ho {3} (.inr rfl)) 3 (by simp [mem_symmDiff])
  exact ⟨f,hf,by simpa [mem_symmDiff] using hf,ht⟩

theorem shared_minimum :
    (bicycleMatroid parallelPairs.native).IsBase {0,2} ∧
      ¬ (bicycleMatroid parallelPairs.native).IsBase {0,1} := by
  have hg := parallelPairs.native_ground
  have h := native_even parallelPairs
  rw [bicycleMatroid_iff_minimum_avoiding hg h,bicycleMatroid_iff_minimum_containing hg h]
  refine ⟨⟨different_pairs,fun T ht ↦ ?_⟩,fun he ↦ forced_pair_test.2 he.1⟩
  rw [ncard_pair (by decide : (0 : Fin 4) ≠ 2),← two_dimension]
  exact (least_odd_avoidingCount hg h).2 ⟨T,rfl,ht⟩

end Examples.MatroidBinaryDelta
