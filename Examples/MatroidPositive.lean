import Applications.Matroid.PositiveCircuits

/-! # The two outcomes for a loop, opposite columns and a coloop -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidPositive
open Applications.Matroid Applications.Matroid.FieldPlucker Function Set

def columns : Fin 4 → Fin 2 → ℚ := ![![0,0],![1,0],![-1,0],![0,1]]

theorem full : ∃ b, minor columns b ≠ 0 := by
  refine ⟨![1,3],?_⟩
  change (Matrix.of fun i j : Fin 2 ↦ columns (![1,3] i) j).det ≠ 0
  rw [Matrix.det_fin_two]
  norm_num [columns]

abbrev M := columnMatroid columns full

theorem loop : M.IsLoop 0 :=
  (column_loop columns full _).mpr (by funext i; fin_cases i <;> rfl)

def pair : Fin 4 → ℚ := ![0,1,1,0]

theorem positive_pair : pair ∈ dependencySpace columns ∧ 0 ≤ pair ∧ 0 < pair 1 := by
  refine ⟨?_,?_,by norm_num [pair]⟩
  · rw [mem_dependencySpace]
    intro i
    fin_cases i <;> norm_num [columns,pair,Fin.sum_univ_succ]
  intro j
  fin_cases j <;> norm_num [pair]

theorem no_separator : ¬ ∃ y ∈ rowSpace columns, 0 ≤ y ∧ 0 < y 1 := by
  apply (positive_circuit_iff columns full 1).mp
  obtain ⟨x,hx,h⟩ := (positive_minimal_iff (dependencySpace columns) 1).mpr ⟨pair,positive_pair⟩
  exact ⟨x,hx.1,((minimalVector_iff columns full x).mp hx).2,h⟩

theorem separator : ∃ y ∈ rowSpace columns, 0 ≤ y ∧ 0 < y 3 := by
  refine ⟨fun j ↦ columns j 1,Submodule.subset_span ⟨1,rfl⟩,?_,by norm_num [columns]⟩
  intro j
  fin_cases j <;> norm_num [columns]

theorem no_positive_circuit :
    ¬ ∃ x ∈ dependencySpace columns, M.IsCircuit (support x) ∧ 0 ≤ x ∧ 0 < x 3 :=
  fun h ↦ (positive_circuit_iff columns full 3).mp h separator

theorem coloop : M.IsColoop 3 := by
  rw [_root_.Matroid.isColoop_iff_forall_mem_isBase]
  intro B hb
  obtain ⟨x,rfl,hx⟩ := (PluckerCoordinates.native_isBase _ _ _).mp hb
  by_contra hn
  have hz (i : Fin 2) : columns (x i) 1 = 0 := by
    have h : x i ≠ 3 := fun he ↦ hn ⟨i,he⟩
    generalize x i = j at *
    fin_cases j <;> norm_num [columns] at *
  apply hx
  change (Matrix.of fun i j : Fin 2 ↦ columns (x i) j).det = 0
  rw [Matrix.det_fin_two]
  simp [hz]

/-- Dropping the constraint at label 2 permits a row positive at 1. -/
theorem partial_constraints :
    ¬ ∃ x ∈ dependencySpace columns, 0 ≤ x ∧ 0 < x 1 ∧ support x ⊆ insert 1 ({1,3} : Set (Fin 4)) := by
  have h := coordinate_alternative (rowSpace columns) 1 {1,3}
  rw [rowSpace_orthogonal] at h
  apply h.mp
  exact ⟨fun i ↦ columns i 0,Submodule.subset_span ⟨0,rfl⟩,by norm_num [columns],
    by norm_num [columns]⟩

theorem empty_constraints : ¬ ∃ y ∈ rowSpace columns, 0 < y 0 := by
  have h := coordinate_alternative (rowSpace columns) 0 ∅
  rw [rowSpace_orthogonal] at h
  rintro ⟨y,hy,hp⟩
  apply h.mp ⟨y,hy,hp,by simp⟩
  refine ⟨Pi.single 0 1,?_,?_,by simp,?_⟩
  · rw [mem_dependencySpace]
    intro i
    fin_cases i <;> norm_num [columns,Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> simp
  · intro i hi
    by_contra hn
    simp [show i ≠ 0 by simpa using hn] at hi

theorem loop_minimal :
    ∃ x, MinimalVector (dependencySpace columns) x ∧ 0 ≤ x ∧ 0 < x 0 := by
  have h := minimal_alternative (rowSpace columns) 0
  rw [rowSpace_orthogonal,positive_minimal_iff] at h
  exact (iff_not_comm.mp h).mpr (by
    rintro ⟨y,hy,_,hp⟩
    exact empty_constraints ⟨y,hy,hp⟩)

end Examples.MatroidPositive
