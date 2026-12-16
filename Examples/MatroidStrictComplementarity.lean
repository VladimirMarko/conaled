import Applications.Matroid.StrictComplementarity
import Examples.MatroidPositive

/-! # Simultaneous witnesses for opposite columns, a loop and a coloop -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidPositive
open Applications.Matroid.FieldPlucker Function Set

theorem dependency_labels :
    positiveSupport (dependencySpace columns) = {0,1,2} := by
  obtain ⟨x,hx,hn,hp⟩ := loop_minimal
  ext i
  fin_cases i
  · exact iff_of_true ⟨x,hx.1,hn,hp⟩ (by simp)
  · exact iff_of_true ⟨pair,positive_pair⟩ (by simp)
  · exact iff_of_true ⟨pair,positive_pair.1,positive_pair.2.1,by norm_num [pair]⟩ (by simp)
  exact iff_of_false (fun h ↦ no_positive_circuit
    ((mem_positiveSupport_dependencySpace columns full 3).mp h)) (by simp)

theorem row_labels : positiveSupport (rowSpace columns) = {3} := by
  have h := dependency_labels
  rw [positiveSupport_dependencySpace] at h
  rw [← compl_compl (positiveSupport _),h]
  ext i
  fin_cases i <;> simp

/-- A single dependency combines the loop with the opposite pair. -/
theorem simultaneous_dependency :
    ∃ y ∈ dependencySpace columns, 0 ≤ y ∧ support y = {0,1,2} := by
  rw [← dependency_labels]
  exact exists_positiveSupport _

theorem forced_partition {x y : Fin 4 → ℚ} (hx : x ∈ rowSpace columns)
    (hy : y ∈ dependencySpace columns) (hn : 0 ≤ x) (hm : 0 ≤ y)
    (hp : ∀ i, 0 < x i + y i) : support x = {3} ∧ support y = {0,1,2} := by
  rw [← row_labels,← dependency_labels]
  rw [← rowSpace_orthogonal] at hy ⊢
  exact (strict_complementarity_iff _ hx hy hn hm).mp hp

theorem partition_realized :
    ∃ x ∈ rowSpace columns, ∃ y ∈ dependencySpace columns,
      0 ≤ x ∧ 0 ≤ y ∧ support x = {3} ∧ support y = {0,1,2} := by
  obtain ⟨x,hx,y,hy,hn,hm,hp⟩ := row_strict_complementarity columns
  exact ⟨x,hx,y,hy,hn,hm,forced_partition hx hy hn hm hp⟩

theorem no_strict_row : ¬ ∃ x ∈ rowSpace columns, ∀ i, 0 < x i :=
  fun h ↦ (strict_row_iff columns).mp h
    ⟨pair,positive_pair.1,positive_pair.2.1,fun he ↦ positive_pair.2.2.ne' (congrFun he 1)⟩

theorem separate_singletons : ∃ x ∈ (⊤ : Submodule ℚ (Fin 2 → ℚ)), 0 ≤ x ∧ ∀ i, 0 < x i := by
  suffices h : (univ : Set (Fin 2)) ⊆ positiveSupport (⊤ : Submodule ℚ (Fin 2 → ℚ)) by
    simpa only [forall_mem_univ] using (simultaneous_positive _ univ.toFinite).mp h
  intro i _
  refine ⟨Pi.single i 1,Submodule.mem_top,?_,by simp⟩
  intro j
  by_cases h : j = i <;> simp [h]

theorem empty_strict_row (v : Fin 0 → Fin 1 → ℚ) :
    ∃ x ∈ rowSpace v, ∀ i, 0 < x i := by
  rw [strict_row_iff]
  rintro ⟨y,_,_,he⟩
  exact he (funext fun i ↦ Fin.elim0 i)

end Examples.MatroidPositive
