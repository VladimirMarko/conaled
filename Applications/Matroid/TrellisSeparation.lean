import Applications.Matroid.TrellisPosition

/-! # Forced separation of two hyperplanes in a narrow column order -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open FieldPlucker Module Submodule Set
variable {k E : Type*} [Field k] {n r : ℕ} (v : E → Fin (r+1) → k) (p : E ≃ Fin n)

/-- Each geometric point has a backup label. -/
def Copied := ∀ x, ∃ y, y ≠ x ∧ v y = v x

/-- Exact support and full rank are independent of the ordering and multiplicities. -/
structure PlaneCover (A B : Submodule k (Fin (r+1) → k)) : Prop where
  left : finrank k A = r
  right : finrank k B = r
  full : A ⊔ B = ⊤
  support : range v = (A : Set _) ∪ B

variable {v} {A B : Submodule k (Fin (r+1) → k)}

theorem PlaneCover.span_eq (h : PlaneCover v A B) : span k (range v) = ⊤ := by
  rw [h.support,span_union,Submodule.span_eq,Submodule.span_eq,h.full]

theorem plane_maximal {U W : Submodule k (Fin (r+1) → k)}
    (hu : finrank k U = r) (hw : W ≠ ⊤) (h : U ≤ W) : W = U := by
  have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hw)
  rw [finrank_top,finrank_pi,Fintype.card_fin] at ht
  by_contra he
  have := finrank_lt_finrank_of_lt (lt_of_le_of_ne h (Ne.symm he))
  omega

theorem PlaneCover.planes (h : PlaneCover v A B)
    {U W : Submodule k (Fin (r+1) → k)} (hu : U ≠ ⊤) (hw : W ≠ ⊤)
    (hc : range v ⊆ (U : Set _) ∪ W) :
    U = A ∧ W = B ∨ U = B ∧ W = A := by
  rw [h.support,union_subset_iff] at hc
  rcases AddSubgroupClass.subset_union.mp hc.1 with a|a <;>
    rcases AddSubgroupClass.subset_union.mp hc.2 with b|b
  · exact (hu (top_unique (h.full ▸ sup_le a b))).elim
  · exact Or.inl ⟨plane_maximal h.left hu a,plane_maximal h.right hw b⟩
  · exact Or.inr ⟨plane_maximal h.right hu b,plane_maximal h.left hw a⟩
  exact (hw (top_unique (h.full ▸ sup_le a b))).elim

theorem first_crossing {P : ℕ → Prop} (h0 : ¬ P 0) (hn : P n) :
    ∃ i < n, ¬ P i ∧ P (i+1) := by
  classical
  have h : ∃ j, P j := ⟨n,hn⟩
  have ht := Nat.find_spec h
  have hl := Nat.find_min' h hn
  cases he : Nat.find h with
  | zero => exact (h0 (he ▸ ht)).elim
  | succ i => exact ⟨i,by omega,Nat.find_min h (by omega),he ▸ ht⟩

theorem keep_suffix (hc : Copied v) {i : ℕ} (hi : i < n)
    (hl : leftSpan v p i ≠ ⊤) (ht : leftSpan v p (i+1) = ⊤) :
    rightSpan v p i = rightSpan v p (i+1) := by
  let x := p.symm ⟨i,hi⟩
  have hx : (p x).val = i := by simp [x]
  obtain ⟨y,hy,he⟩ := hc x
  have hxy : (p y).val ≠ i := fun h => hy (p.injective (Fin.ext (h.trans hx.symm)))
  have hnew (z : E) (hz : (p z).val = i) : z = x :=
    p.injective (Fin.ext (hz.trans hx.symm))
  have hys : i < (p y).val := by
    by_contra hh
    apply hl
    apply top_unique
    rw [← ht]
    apply span_mono
    rintro _ ⟨z,hz,rfl⟩
    change (p z).val < i+1 at hz
    by_cases h : (p z).val = i
    · exact ⟨y,show (p y).val < i by omega,he.trans (congrArg v (hnew z h).symm)⟩
    exact ⟨z,show (p z).val < i by omega,rfl⟩
  refine le_antisymm (span_mono ?_) (right_anti v p (Nat.le_succ i))
  rintro _ ⟨z,hz,rfl⟩
  change ¬ (p z).val < i at hz
  by_cases h : (p z).val = i
  · exact ⟨y,show ¬ (p y).val < i+1 by omega,he.trans (congrArg v (hnew z h).symm)⟩
  exact ⟨z,show ¬ (p z).val < i+1 by omega,rfl⟩

variable [Fintype E]

theorem PlaneCover.cut_eq (h : PlaneCover v A B) (i : ℕ) :
    atCut v p i + (r+1) = finrank k (leftSpan v p i) + finrank k (rightSpan v p i) := by
  have he := atCut_add v p i
  rw [h.span_eq,finrank_top,finrank_pi,Fintype.card_fin] at he
  exact he

/-- At the first spanning step the remaining columns still span one plane.
The preceding prefix spans the other. In particular a narrower order is impossible. -/
theorem PlaneCover.separate (h : PlaneCover v A B) (hc : Copied v) {w : ℕ}
    (hp : ∀ i ≤ n, atCut v p i ≤ w) (hw : w ≤ r) :
    w = r ∧ ∃ i ≤ n, (leftSpan v p i = A ∧ rightSpan v p i = B) ∨
      (leftSpan v p i = B ∧ rightSpan v p i = A) := by
  have h0 : leftSpan v p 0 ≠ ⊤ := by simp [leftSpan,prior_zero]
  have hn : leftSpan v p n = ⊤ := by rw [leftSpan,prior_all,image_univ,h.span_eq]
  obtain ⟨i,hi,hl,ht⟩ := first_crossing (P := fun i => leftSpan v p i = ⊤) h0 hn
  have hs := keep_suffix p hc hi hl ht
  have hd := h.cut_eq p (i+1)
  rw [ht,finrank_top,finrank_pi,Fintype.card_fin,← hs] at hd
  have hb := hp (i+1) hi
  have hr : rightSpan v p i ≠ ⊤ := by
    intro he
    rw [he,finrank_top,finrank_pi,Fintype.card_fin] at hd
    omega
  have hu : range v ⊆ (leftSpan v p i : Set _) ∪ rightSpan v p i := by
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ prior p i
    · exact Or.inl (subset_span (mem_image_of_mem v hx))
    exact Or.inr (subset_span (mem_image_of_mem v (mem_compl hx)))
  have he := h.planes hl hr hu
  refine ⟨?_,i,hi.le,he⟩
  rcases he with ⟨_,he⟩|⟨_,he⟩
  · rw [he,h.right] at hd; omega
  rw [he,h.left] at hd; omega

end Applications.Matroid.TrellisOrder
