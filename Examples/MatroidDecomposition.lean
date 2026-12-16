import Applications.Matroid.DependencyDecomposition
import Examples.MatroidCoefficients

/-! # Prescribed pivots, disjoint binary circuits and a failure over the rationals -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidDecomposition
open Applications.Matroid FieldPlucker Function Set

/-- Three copies of the same nonzero column. -/
def copies : Fin 3 → Fin 1 → ℚ := fun _ _ ↦ 1

theorem full : ∃ b, minor copies b ≠ 0 := by
  refine ⟨fun _ ↦ 0,?_⟩
  change (Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℚ))).det ≠ 0
  rw [Matrix.det_fin_one]
  exact one_ne_zero

abbrev M := columnMatroid copies full

def triple : Fin 3 → ℚ := ![1,1,-2]

theorem triple_mem : triple ∈ dependencySpace copies := by
  rw [mem_dependencySpace]
  intro i
  norm_num [copies,triple,Fin.sum_univ_succ]

theorem triple_support : support triple = univ := by
  ext i
  fin_cases i <;> norm_num [mem_support,triple]

theorem prescribed :
    ∃ y ∈ dependencySpace copies, M.IsCircuit (support y) ∧ y 2 = -2 := by
  obtain ⟨y,hm,_,he⟩ := exists_minimal_at triple_mem (toFinite _)
    (show 2 ∈ support triple by rw [triple_support]; trivial)
  exact ⟨y,hm.1,((minimalVector_iff copies full y).mp hm).2,he⟩

theorem triple_decomposes :
    ∃ l : List (Fin 3 → ℚ), l.sum = triple ∧ l.length ≤ 3 ∧
      ∀ y ∈ l, y ∈ dependencySpace copies ∧ M.IsCircuit (support y) := by
  simpa [triple_support,Nat.card_eq_fintype_card] using!
    dependency_decomposition copies full triple_mem

theorem circuit_size {C : Set (Fin 3)} (h : M.IsCircuit C) : C.ncard = 2 := by
  obtain ⟨e,he⟩ := h.nonempty
  obtain ⟨B,hb,hs⟩ := (h.sdiff_singleton_isBasis he).indep.exists_isBase_superset
  have hu := ncard_le_ncard hs
  have hB : B.ncard = 1 := PluckerCoordinates.IsBase.ncard
    ((PluckerCoordinates.native_isBase _ _ B).mp hb)
  rw [ncard_sdiff_singleton_of_mem he,hB] at hu
  have hp := ncard_le_ncard (singleton_subset_iff.mpr he)
  rw [ncard_singleton] at hp
  have hn : C.ncard ≠ 1 := by
    intro hc
    obtain ⟨i,rfl⟩ := ncard_eq_one.mp hc
    have hz := (column_loop copies full i).mp (_root_.Matroid.singleton_isCircuit.mp h)
    exact one_ne_zero (congrFun hz 0 : (1 : ℚ) = 0)
  omega

/-- The support has size three, and no two of the pairs are disjoint. -/
theorem no_disjoint :
    ¬ ∃ l : List (Set (Fin 3)), l.Pairwise Disjoint ∧ support triple = ⋃ C ∈ l, C ∧
      ∀ C ∈ l, M.IsCircuit C := by
  rintro ⟨l,hp,he,hm⟩
  rw [triple_support] at he
  match l with
  | [] => simp at he
  | [C] =>
    have hc := circuit_size (hm C (by simp))
    simp at he
    simp [← he,Nat.card_eq_fintype_card] at hc
  | C :: D :: l =>
    have hc := circuit_size (hm C (by simp))
    have hd := circuit_size (hm D (by simp))
    have hu := (C ∪ D).ncard_le_card
    rw [ncard_union_eq ((List.pairwise_cons.mp hp).1 D (by simp)),hc,hd,Nat.card_fin] at hu
    contradiction

open MatroidCoefficients

theorem binary_cover {x : Fin 6 → ZMod 2}
    (hx : x ∈ dependencySpace (sixColumns (ZMod 2))) :
    ∃ l : List (Set (Fin 6)), l.Pairwise Disjoint ∧ support x = ⋃ C ∈ l, C ∧
      ∀ C ∈ l, ((sixCoordinates (ZMod 2)).native (sixCoordinates_strong _).weak).IsCircuit C :=
  Binary.disjoint_circuits _ ⟨![0,1,2],by rw [sixColumns_minor]; exact one_ne_zero⟩ hx

end Examples.MatroidDecomposition
