import Applications.Matroid.BinaryKernel
import Examples.MatroidColumns
import Examples.MatroidCoefficients

/-! # Minimal dependencies, nonminimal supports and binary rows -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidDependencySupport
open Applications.Matroid FieldPlucker MatroidColumns Function Set

theorem loop_support :
    Minimal (fun S ↦ ∃ x ∈ dependencySpace columns, x ≠ 0 ∧ support x = S) {0} := by
  apply (column_isCircuit columns full _).mp
  exact ((column_loop columns full 0).mpr (by funext i; fin_cases i <;> rfl)).isCircuit

def relation : Fin 4 → ℚ := ![0,2,-1,0]

theorem relation_mem : relation ∈ dependencySpace columns := by
  rw [mem_dependencySpace]
  intro i
  fin_cases i <;> norm_num [columns,relation,Fin.sum_univ_succ]

theorem relation_support : support relation = {1,2} := by
  ext i
  fin_cases i <;> norm_num [relation,mem_support]

theorem parallel_circuit : configuration.IsCircuit {1,2} := by
  rw [_root_.Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨(column_dep columns full _).mpr ⟨relation,relation_mem,
    support_nonempty_iff.mp (by rw [relation_support]; simp),relation_support.le⟩,?_⟩
  rintro i (rfl | h)
  · rw [insert_sdiff_self_of_notMem (by decide : (1 : Fin 4) ∉ ({2} : Set (Fin 4)))]
    exact twice.property.indep
  have : i = 2 := h
  subst i
  rw [show ({1,2} : Set (Fin 4)) \ {2} = {1} by ext j; fin_cases j <;> simp]
  exact first.property.indep

theorem forced_ratio (x : Fin 4 → ℚ) (hx : x ∈ dependencySpace columns)
    (hs : support x = {1,2}) : ∃ a : ℚˣ, x = (a : ℚ) • relation :=
  unit_smul_of_minimal_support ((column_isCircuit columns full _).mp parallel_circuit)
    relation_mem hx relation_support hs

/-- Adding the loop coefficient creates a dependency that is not a circuit. -/
theorem nonminimal :
    let x : Fin 4 → ℚ := ![1,2,-1,0]
    x ∈ dependencySpace columns ∧ x ≠ 0 ∧ ¬ configuration.IsCircuit (support x) := by
  intro x
  have hs : support x = {0,1,2} := by
    ext i
    fin_cases i <;> norm_num [x,mem_support]
  refine ⟨?_,support_nonempty_iff.mp (by rw [hs]; simp),?_⟩
  · rw [mem_dependencySpace]
    intro i
    fin_cases i <;> norm_num [columns,x,Fin.sum_univ_succ]
  rw [hs]
  intro hc
  have he := (_root_.Matroid.isCircuit_iff.mp hc).2 parallel_circuit.dep (by simp)
  have : (0 : Fin 4) ∈ ({1,2} : Set (Fin 4)) := he.symm ▸ mem_insert 0 _
  simp at this

open MatroidCoefficients

theorem binary_triangle :
    let x : Fin 6 → ZMod 2 := ![0,0,0,1,1,1]
    x ∈ Binary.circuitSpan (columnMatroid (sixColumns (ZMod 2))
      ⟨![0,1,2],by rw [sixColumns_minor]; exact one_ne_zero⟩) ∧
    ∀ w ∈ rowSpace (sixColumns (ZMod 2)), dotProduct w x = 0 := by
  intro x
  have hx : x ∈ dependencySpace (sixColumns (ZMod 2)) := by
    rw [mem_dependencySpace]
    intro i
    fin_cases i <;> simp [x,sixColumns,Fin.sum_univ_succ] <;> decide
  have hv : ∃ b, minor (sixColumns (ZMod 2)) b ≠ 0 :=
    ⟨![0,1,2],by rw [sixColumns_minor]; exact one_ne_zero⟩
  have hs := (Binary.circuitSpan_eq_kernel _ hv).symm ▸ hx
  exact ⟨hs,(Binary.mem_circuitSpan_iff_rowSpace _ hv x).mp hs⟩

end Examples.MatroidDependencySupport
