import Applications.Matroid.TrellisSeparation

/-! # A repeated spanning family forces many expensive cuts -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open FieldPlucker Module Submodule Set

variable {k E : Type*} [Field k] {n r m : ℕ} {v : E → Fin (r+1) → k} (p : E ≃ Fin n)
  {A B : Submodule k (Fin (r+1) → k)}

theorem left_reverse {i : ℕ} (hi : i ≤ n) :
    leftSpan v (p.trans Fin.revPerm) (n-i) = rightSpan v p i := by
  rw [leftSpan,prior_reverse p (Nat.sub_le n i),Nat.sub_sub_self hi,rightSpan]

theorem right_reverse {i : ℕ} (hi : i ≤ n) :
    rightSpan v (p.trans Fin.revPerm) (n-i) = leftSpan v p i := by
  rw [rightSpan,prior_reverse p (Nat.sub_le n i),Nat.sub_sub_self hi,compl_compl,leftSpan]

/-- Each chosen column outside B has at least m distinct labels. -/
def Heavy (v : E → Fin (r+1) → k) (A B : Submodule k (Fin (r+1) → k)) (m : ℕ) :=
  A ≤ span k {z | z ∉ B ∧ ∃ f : Fin m ↪ E, ∀ j, v (f j) = z}

/-- Every subspace missing part of A misses at least m labels outside B. -/
def Spread (v : E → Fin (r+1) → k) (A B : Submodule k (Fin (r+1) → k)) (m : ℕ) :=
  ∀ U : Submodule k (Fin (r+1) → k), ¬ A ≤ U →
    ∃ f : Fin m ↪ E, ∀ j, v (f j) ∉ B ∧ v (f j) ∉ U

theorem Heavy.spread (hm : Heavy v A B m) : Spread v A B m := by
  intro U hpre
  have hn : ¬ {z | z ∉ B ∧ ∃ f : Fin m ↪ E, ∀ j, v (f j) = z} ⊆ U :=
    fun hs => hpre (hm.trans (span_le.mpr hs))
  obtain ⟨z,⟨hz,f,hf⟩,hnz⟩ := not_subset.mp hn
  exact ⟨f,fun j => by rw [hf]; exact ⟨hz,hnz⟩⟩

variable [Fintype E]

private theorem heavy_front (h : RigidCover v A B) (hm : Spread v A B m)
    {j : ℕ} (hl : leftSpan v p j = A) (hr : rightSpan v p j = B) :
    (m-1) * (2 * 2^r) ≤ work v p := by
  classical
  have h0 : ¬ A ≤ leftSpan v p 0 := by
    rw [leftSpan,prior_zero,image_empty,span_empty]
    intro ha
    have hb := h.full
    rw [bot_unique ha,bot_sup_eq] at hb
    have hd := h.right
    rw [hb,finrank_top,finrank_pi,Fintype.card_fin] at hd
    omega
  obtain ⟨i,hi,hpre,hpost⟩ := first_crossing (P := fun i => A ≤ leftSpan v p i) h0 hl.ge
  obtain ⟨f,hf⟩ := hm _ hpre
  have hpos (a : Fin m) : i ≤ (p (f a)).val ∧ (p (f a)).val < j := by
    constructor
    · by_contra! hx
      exact (hf a).2 (subset_span (mem_image_of_mem v (show f a ∈ prior p i from hx)))
    by_contra! hx
    apply (hf a).1
    rw [← hr]
    exact subset_span (mem_image_of_mem v (show f a ∈ (prior p j)ᶜ from not_lt.mpr hx))
  have hin : i < n := by
    by_contra! he
    have heq : prior p i = univ := by
      ext x
      exact iff_of_true (lt_of_lt_of_le (p x).isLt he) (mem_univ _)
    exact hpre (by rw [leftSpan,heq,image_univ,h.span_eq]; exact le_top)
  let S := (Finset.univ.image f).erase (p.symm ⟨i,hin⟩)
  have hs : m-1 ≤ S.card := by
    have he : (Finset.univ.image f).card - 1 ≤ S.card := Finset.pred_card_le_card_erase
    rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Fintype.card_fin] at he
    exact he
  rw [work_labels]
  calc
    _ ≤ ∑ _x ∈ S, 2 * 2^r := by rw [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hs
    _ ≤ ∑ x ∈ S, 2 * 2^atCut v p (p x).val := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hh,hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ha,hb⟩ := hpos a
      have ht : i < (p (f a)).val := by
        refine lt_of_le_of_ne ha fun he => hh (p.injective ?_)
        rw [p.apply_symm_apply]
        exact Fin.ext he.symm
      have he : leftSpan v p (p (f a)).val = A :=
        le_antisymm ((left_mono v p hb.le).trans hl.le) (hpost.trans (left_mono v p ht))
      have hu : rightSpan v p (p (f a)).val = ⊤ := by
        by_contra hu
        have eq := plane_maximal h.right hu (hr.ge.trans (right_anti v p hb.le))
        apply (hf a).1
        rw [← eq]
        exact subset_span (mem_image_of_mem v
          (show f a ∈ (prior p (p (f a)).val)ᶜ from Nat.lt_irrefl (p (f a)).val))
      have hc := h.cut_eq p (p (f a)).val
      rw [he,h.left,hu,finrank_top,finrank_pi,Fintype.card_fin] at hc
      rw [show atCut v p (p (f a)).val = r by omega]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem RigidCover.spread_bound (h : RigidCover v A B) (hc : Backup v)
    (hm : Spread v A B m) (hp : price (dependencySpace v) .peak (List.ofFn p.symm) ≤ r) :
    (m-1) * (2 * 2^r) ≤ work v p := by
  obtain ⟨_,i,hi,hs⟩ := h.separate p hc ((peak_iff v p r).mp hp) le_rfl
  rcases hs with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact heavy_front p h hm hl hr
  rw [← work_reverse]
  exact heavy_front _ h hm ((left_reverse p hi).trans hr) ((right_reverse p hi).trans hl)

theorem PlaneCover.heavy_bound (h : PlaneCover v A B) (hc : Copied v)
    (hm : Heavy v A B m) (hp : price (dependencySpace v) .peak (List.ofFn p.symm) ≤ r) :
    (m-1) * (2 * 2^r) ≤ work v p :=
  h.rigid.spread_bound p hc.backup hm.spread hp

end Applications.Matroid.TrellisOrder
