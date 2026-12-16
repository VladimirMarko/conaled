import Applications.Matroid.ConformalDecomposition
import Examples.MatroidDecomposition

/-! # Conformality distinguishes dependencies on three equal columns -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidConformal
open Applications.Matroid FieldPlucker MatroidDecomposition Function Set Coefficients.SignTract

private theorem minimal_pair {x : Fin 3 → ℚ} (hx : x ∈ dependencySpace copies)
    (h : (support x).ncard = 2) : MinimalVector (dependencySpace copies) x := by
  have hn : x ≠ 0 := support_nonempty_iff.mp (nonempty_of_ncard_ne_zero (by omega))
  have hd := (column_dep copies full _).mpr ⟨x,hx,hn,Subset.rfl⟩
  obtain ⟨C,hs,hc⟩ := hd.exists_isCircuit_subset
  have he := eq_of_subset_of_ncard_le hs (by rw [circuit_size hc,h])
  exact (minimalVector_iff copies full x).mpr ⟨hx,he ▸ hc⟩

def left : Fin 3 → ℚ := ![1,0,-1]
def right : Fin 3 → ℚ := ![0,1,-1]

theorem overlapping :
    left + right = triple ∧ 2 ∈ support left ∩ support right ∧
    MinimalVector (dependencySpace copies) left ∧ Conformal left triple ∧
    MinimalVector (dependencySpace copies) right ∧ Conformal right triple := by
  refine ⟨?_,?_,minimal_pair ?_ ?_,?_,minimal_pair ?_ ?_,?_⟩
  · funext i
    fin_cases i <;> norm_num [left,right,triple]
  · simp [mem_support,left,right]
  · simp [mem_dependencySpace,copies,left,Fin.sum_univ_succ]
  · have h : support left = {0,2} := by ext i; fin_cases i <;> norm_num [mem_support,left]
    rw [h,ncard_pair (by decide : (0 : Fin 3) ≠ 2)]
  · intro i
    fin_cases i <;> norm_num [mem_support,left,triple]
  · simp [mem_dependencySpace,copies,right,Fin.sum_univ_succ]
  · have h : support right = {1,2} := by ext i; fin_cases i <;> norm_num [mem_support,right]
    rw [h,ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
  · intro i
    fin_cases i <;> norm_num [mem_support,right,triple]

theorem incompatible :
    let y : Fin 3 → ℚ := ![1,-1,0]
    MinimalVector (dependencySpace copies) y ∧ support y ⊆ support triple ∧
      ¬ Conformal y triple := by
  intro y
  refine ⟨minimal_pair ?_ ?_,by simp [triple_support],?_⟩
  · simp [mem_dependencySpace,copies,y,Fin.sum_univ_succ]
  · have h : support y = {0,1} := by ext i; fin_cases i <;> norm_num [mem_support,y]
    rw [h,ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  intro h
  have hp := h 1 (by simp [mem_support,y])
  norm_num [y,triple] at hp

theorem signed_triple :
    ∃ l : List (Fin 3 → ℚ), l.sum = triple ∧ l.length ≤ 3 ∧
      ∀ y ∈ l, y ∈ dependencySpace copies ∧ M.IsCircuit (support y) ∧
        ∀ i ∈ support y, signMap ℚ (y i) = signMap ℚ (triple i) := by
  simpa [triple_support,Nat.card_eq_fintype_card] using!
    signed_dependencies copies full triple_mem

theorem zero_input {k E : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    (W : Submodule k (E → k)) :
    ∃ l : List (E → k), l.sum = 0 ∧ l = [] ∧
      ∀ y ∈ l, MinimalVector W y ∧ Conformal y 0 := by
  obtain ⟨l,he,hl,hm⟩ := conformal_decomposition W.zero_mem (by simp)
  exact ⟨l,he,by simpa using hl,hm⟩

end Examples.MatroidConformal
