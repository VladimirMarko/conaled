import Applications.Matroid.TrellisPeak
import Applications.Matroid.TrellisCandidates

/-! # Prefix spans and candidate counts indexed by label position -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open FieldPlucker Module Submodule Set

variable {k E : Type*} [Field k] {n r : ℕ} (v : E → Fin r → k) (p : E ≃ Fin n)

def prior (i : ℕ) : Set E := {x | (p x).val < i}

def leftSpan (i : ℕ) := span k (v '' prior p i)
def rightSpan (i : ℕ) := span k (v '' (prior p i)ᶜ)

def atCut [Fintype E] (i : ℕ) := finrank k (CodeState (dependencySpace v) (prior p i))

theorem prior_mono : Monotone (prior p) := fun _ _ h _ hx => lt_of_lt_of_le hx h

theorem left_mono : Monotone (leftSpan v p) :=
  fun _ _ h => span_mono (image_mono (prior_mono p h))

theorem right_anti : Antitone (rightSpan v p) :=
  fun _ _ h => span_mono (image_mono (compl_subset_compl.mpr (prior_mono p h)))

theorem prior_zero : prior p 0 = ∅ := by ext; simp [prior]
theorem prior_all : prior p n = univ := by ext; simp [prior]

variable [Fintype E]

theorem atCut_add (i : ℕ) :
    atCut v p i + finrank k (span k (range v)) =
      finrank k (leftSpan v p i) + finrank k (rightSpan v p i) := by
  unfold atCut leftSpan rightSpan
  rw [← rowSpace_orthogonal,finrank_codeState_dual,← finrank_rowSpace_eq,
    finrank_codeState_add,finrank_puncture_rowSpace,finrank_puncture_rowSpace]

theorem cut_bounds (i : ℕ) :
    atCut v p i ≤ finrank k (leftSpan v p i) ∧ atCut v p i ≤ finrank k (rightSpan v p i) := by
  have h : ∀ S : Set E, finrank k (span k (v '' S)) ≤ finrank k (span k (range v)) :=
    fun S => finrank_mono (span_mono (image_subset_range _ _))
  have he := atCut_add v p i
  unfold leftSpan rightSpan at *
  have hl := h (prior p i)
  have hr := h (prior p i)ᶜ
  omega

theorem atCut_drop (i : ℕ) (hi : i ≤ n) :
    atCut v p i = dimension (dependencySpace v) ((List.ofFn p.symm).drop i) := by
  let j : Fin (n+1) := ⟨i,by omega⟩
  change _ = dimension _ ((List.ofFn p.symm).drop j.val)
  unfold dimension
  rw [suffix,← (complementState _ _).finrank_eq]
  rfl

theorem peak_iff (w : ℕ) :
    price (dependencySpace v) .peak (List.ofFn p.symm) ≤ w ↔ ∀ i ≤ n, atCut v p i ≤ w := by
  rw [peak_le,List.length_ofFn]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [atCut_drop v p i hi]

def work := ∑ i ∈ Finset.range n, 2 * 2 ^ atCut v p i

omit [Fintype E] in
private theorem sum_drop (C : Submodule k (E → k)) (xs : List E) :
    price C .tests xs = ∑ i ∈ Finset.range xs.length, 2 * 2 ^ dimension C (xs.drop i) := by
  induction xs with
  | nil => simp [price,SubsetOrder.score]
  | cons x xs ih =>
    rw [price_cons,charge,ih,List.length_cons,Finset.sum_range_succ']
    simp only [List.drop_succ_cons,List.drop_zero,add_comm]

theorem price_work : price (dependencySpace v) .tests (List.ofFn p.symm) = work v p := by
  rw [sum_drop,List.length_ofFn]
  exact Finset.sum_congr rfl fun i hi => by rw [atCut_drop v p i (Finset.mem_range.mp hi).le]

theorem work_labels : work v p = ∑ x, 2 * 2 ^ atCut v p (p x).val := by
  rw [work,← Fin.sum_univ_eq_sum_range (fun i => 2 * 2 ^ atCut v p i) n]
  exact (Fintype.sum_equiv p _ _ (fun x => rfl)).symm

omit [Fintype E] in
theorem prior_reverse {i : ℕ} (hi : i ≤ n) :
    prior (p.trans Fin.revPerm) i = (prior p (n-i))ᶜ := by
  ext x
  simp only [prior,mem_ofPred_eq,mem_compl_iff,Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev]
  omega

theorem atCut_reverse {i : ℕ} (hi : i ≤ n) :
    atCut v (p.trans Fin.revPerm) i = atCut v p (n-i) := by
  unfold atCut
  rw [prior_reverse p hi,← (complementState _ _).finrank_eq]

theorem work_reverse : work v (p.trans Fin.revPerm) = work v p := by
  let f := fun i => 2 * 2 ^ atCut v p i
  have hend : f n = f 0 := by
    unfold f atCut
    rw [prior_zero,prior_all,← compl_empty,← (complementState _ _).finrank_eq]
  have h := Finset.sum_range_reflect f (n+1)
  rw [Finset.sum_range_succ,Finset.sum_range_succ f] at h
  apply Nat.add_right_cancel (m := f 0)
  rw [← hend]
  unfold work
  change _ = (∑ i ∈ Finset.range n, f i) + f n
  rw [← h]
  simp only [Nat.add_sub_cancel,Nat.sub_self,hend]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [atCut_reverse v p (Finset.mem_range.mp hi).le]

end Applications.Matroid.TrellisOrder
