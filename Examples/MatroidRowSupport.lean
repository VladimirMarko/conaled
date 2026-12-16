import Applications.Matroid.PositiveCocircuits
import Examples.MatroidPositive

/-! # Separating rows and the signs of cocircuits -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidRowSupport
open Applications.Matroid.FieldPlucker MatroidPositive Function Set

theorem loop_outcome :
    M.IsLoop 0 ∧ ¬ ∃ y ∈ rowSpace columns, M.IsCocircuit (support y) ∧ 0 ≤ y ∧ 0 < y 0 := by
  refine ⟨loop,(circuit_cocircuit_alternative columns full 0).mp ?_⟩
  obtain ⟨x,hx,h⟩ := loop_minimal
  exact ⟨x,hx.1,((minimalVector_iff columns full x).mp hx).2,h⟩

theorem singleton_row :
    ∃ y ∈ rowSpace columns, M.IsCocircuit (support y) ∧ support y = {3} ∧ 0 ≤ y ∧ 0 < y 3 := by
  let y : Fin 4 → ℚ := fun i ↦ columns i 1
  have hs : support y = {3} := by
    ext i
    fin_cases i <;> norm_num [mem_support,y,columns]
  refine ⟨y,Submodule.subset_span ⟨1,rfl⟩,hs.symm ▸ coloop.isCocircuit,hs,?_,by norm_num [y,columns]⟩
  intro i
  fin_cases i <;> norm_num [y,columns]

theorem coloop_outcome :
    ∃ y ∈ rowSpace columns, M.IsCocircuit (support y) ∧ 0 ≤ y ∧ 0 < y 3 :=
  (iff_not_comm.mp (circuit_cocircuit_alternative columns full 3)).mpr no_positive_circuit

theorem outside_closure : 3 ∉ M.closure {0,1,2} := by
  obtain ⟨y,hy,_,hs,_,hp⟩ := singleton_row
  refine (outside_closure_iff_row columns full _ _).mpr ⟨y,hy,hp.ne',?_⟩
  intro i hi
  exact notMem_support.mp (by rw [hs]; fin_cases i <;> simp_all)

/-- Opposite columns occur together in every row support. -/
theorem pair_cocircuit : M.IsCocircuit {1,2} := by
  let y : Fin 4 → ℚ := fun i ↦ columns i 0
  have hs : support y = {1,2} := by
    ext i
    fin_cases i <;> norm_num [mem_support,y,columns]
  apply (column_isCocircuit columns full _).mpr
  refine ⟨⟨y,Submodule.subset_span ⟨0,rfl⟩,support_nonempty_iff.mp (by rw [hs]; simp),hs⟩,?_⟩
  rintro _ ⟨x,hx,hn,rfl⟩ ht
  have he := (mem_dependencySpace_iff_rowSpace columns pair).mp positive_pair.1 x hx
  have he' : x 1 + x 2 = 0 := by simpa [dotProduct,Fin.sum_univ_succ,pair] using he
  obtain ⟨i,hi⟩ := support_nonempty_iff.mpr hn
  have h : x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    rcases ht hi with rfl | h
    · exact Or.inl hi
    · exact Or.inr ((show i = 2 from h) ▸ hi : 2 ∈ support x)
  rw [show x 1 = -x 2 from eq_neg_of_add_eq_zero_left he'] at h
  simp only [neg_ne_zero,or_self] at h
  exact insert_subset (by rw [mem_support,eq_neg_of_add_eq_zero_left he']; exact neg_ne_zero.mpr h)
    (singleton_subset_iff.mpr h)

theorem no_positive_pair_row :
    ¬ ∃ y ∈ rowSpace columns, M.IsCocircuit (support y) ∧ 0 ≤ y ∧ 0 < y 1 :=
  fun h ↦ no_separator ((positive_cocircuit_iff columns full 1).mp h)

end Examples.MatroidRowSupport
