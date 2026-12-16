import Applications.Matroid.SignedOrthogonality
import Examples.MatroidSignedCircuits
import Examples.MatroidPositive

/-! # Exact zeros and free magnitudes in row signs -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidSignPattern
open Applications.Matroid FieldPlucker Coefficients Coefficients.SignTract
open MatroidDecomposition MatroidSignedCircuits Function

theorem all_zero {E : Type*} [Fintype E] (W : Submodule ℚ (E → ℚ)) :
    ∃ x ∈ W, ∀ i, signMap ℚ (x i) = 0 := by
  apply (exists_signs_iff W 0).mpr
  intro y _
  simp

theorem empty (W : Submodule ℚ (Fin 0 → ℚ)) (s : Fin 0 → SignType) :
    ∃ x ∈ W, ∀ i, signMap ℚ (x i) = s i := by
  apply (exists_signs_iff W s).mpr
  intro y _
  rw [null_signs_iff]
  simp

theorem copies_positive : ∃ x ∈ rowSpace copies, ∀ i, signMap ℚ (x i) = 1 :=
  ⟨fun i ↦ copies i 0,Submodule.subset_span ⟨0,rfl⟩,fun _ ↦ by simp [copies]⟩

/-- With the first two signs unchanged, prescribing a zero at the
last copy leaves a positive product and no negative one. -/
theorem forced_zero_fails :
    ¬ ∃ x ∈ rowSpace copies, ∀ i, signMap ℚ (x i) = ![1,1,0] i := by
  intro h
  have hn := (row_signs_iff copies ![1,1,0]).mp h X signed_X
  obtain ⟨j,hj⟩ := ((null_signs_iff _).mp hn).mp ⟨0,by decide⟩
  fin_cases j <;> simp [X] at hj

open MatroidPositive in
/-- This target has incompatible magnitudes at the opposite columns,
yet its sign pattern passes every circuit test. -/
theorem mixed :
    let s : Fin 4 → ℚ := ![0,2,-3,0]
    s ∉ rowSpace columns ∧ ∀ y ∈ dependencySpace columns,
      M.IsCircuit (support y) → (∀ i, s i * y i = 0) ∨
        ((∃ i, 0 < s i * y i) ∧ ∃ j, s j * y j < 0) := by
  intro s
  constructor
  · intro hs
    have hp := (mem_dependencySpace_iff_rowSpace columns pair).mp positive_pair.1 s hs
    norm_num [dotProduct,s,pair,Fin.sum_univ_succ] at hp
  apply (row_signs_iff_circuits columns MatroidPositive.full s).mp
  refine ⟨fun j ↦ columns j 0,Submodule.subset_span ⟨0,rfl⟩,?_⟩
  intro i
  fin_cases i <;> norm_num [signMap_apply,columns,s]

end Examples.MatroidSignPattern
