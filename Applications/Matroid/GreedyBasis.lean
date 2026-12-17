import Applications.Matroid.Krasner

/-! # Minimum-weight bases in a prescribed label order -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set
variable {E : Type*} {M : _root_.Matroid E} {I B : Set E} {e : E}

/-- An independence oracle suffices. Equal weights are resolved in list order. -/
def greedyScan (M : _root_.Matroid E) [DecidablePred M.Indep] (I : Set E) (xs : List E) : Set E :=
  xs.foldl (fun A i ↦ if M.Indep (insert i A) then insert i A else A) I

/-- Insert an element while preserving a prescribed independent part of the basis. -/
theorem exchange_into (hb : M.IsBase B)
    (he : M.Indep (insert e I)) (hn : e ∉ B) :
    ∃ f ∈ B \ I, M.IsBase (insert e (B \ {f})) := by
  obtain ⟨C,hc,hs⟩ := he.exists_isBase_superset
  have hg := hb.subset_ground
  have ht := hc.subset_ground
  obtain ⟨f,hf,h⟩ := hb.compl_isBase_dual.exchange hc.compl_isBase_dual (e := e) (by grind)
  refine ⟨f,by grind,?_⟩
  have heq : M.E \ insert f ((M.E \ B) \ {e}) = insert e (B \ {f}) := by ext; grind
  rw [← heq]
  exact h.compl_isBase_of_dual

variable [Fintype E]

/-- Sum of the weights of the selected labels. -/
noncomputable def labelCost (w : E → ℤ) (A : Set E) : ℤ := ∑ i, A.indicator w i

theorem labelCost_insert (w : E → ℤ) (hn : e ∉ B) :
    labelCost w (insert e B) = w e + labelCost w B := by
  classical
  have he (i : E) : (insert e B).indicator w i = (if i = e then w e else 0) + B.indicator w i := by
    by_cases h : i = e
    · subst i; simp [hn]
    simp [indicator,h]
  simp [labelCost,he,Finset.sum_add_distrib]

private theorem cost_exchange (w : E → ℤ) {f : E} (hn : e ∉ B) (hf : f ∈ B) (hl : w e ≤ w f) :
    labelCost w (insert e (B \ {f})) ≤ labelCost w B := by
  have he := labelCost_insert (B := B \ {f}) (e := f) w (by simp)
  rw [insert_sdiff_singleton,insert_eq_of_mem hf] at he
  rw [labelCost_insert w (by grind : e ∉ B \ {f}),he]
  exact add_le_add_left hl _

variable [DecidablePred M.Indep]

/-- Complete a partial independent set. It suffices for the remaining
list to cover every possible extension to a basis. -/
theorem greedyScan_minimum (w : E → ℤ) (xs : List E)
    (hs : xs.Pairwise (fun i j ↦ w i ≤ w j)) (hi : M.Indep I)
    (hc : ∀ B, M.IsBase B → I ⊆ B → ∀ i ∈ B \ I, i ∈ xs) :
    M.IsBase (greedyScan M I xs) ∧ I ⊆ greedyScan M I xs ∧
    ∀ B, M.IsBase B → I ⊆ B → labelCost w (greedyScan M I xs) ≤ labelCost w B := by
  induction xs generalizing I with
  | nil =>
    have he (B) (hb : M.IsBase B) (h : I ⊆ B) : B = I :=
      Subset.antisymm (fun i h' ↦ by by_contra hn; simpa using hc B hb h i ⟨h',hn⟩) h
    obtain ⟨B,hb,h⟩ := hi.exists_isBase_superset
    rw [he B hb h] at hb
    exact ⟨hb,Subset.rfl,fun C hC hI ↦ by rw [he C hC hI]; exact le_rfl⟩
  | cons e xs ih =>
    obtain ⟨hle,ht⟩ := List.pairwise_cons.mp hs
    by_cases ha : M.Indep (insert e I)
    · have hstep : greedyScan M I (e :: xs) = greedyScan M (insert e I) xs := by
        simp [greedyScan,ha]
      rw [hstep]
      have hc' (B) (hb : M.IsBase B) (h : insert e I ⊆ B) (i) (hf : i ∈ B \ insert e I) : i ∈ xs :=
        (List.mem_cons.mp (hc B hb (by grind) i (by grind))).resolve_left (by grind)
      obtain ⟨hb,hsub,hm⟩ := ih ht ha hc'
      refine ⟨hb,by grind,?_⟩
      intro B hB hI
      by_cases hn : e ∈ B
      · exact hm B hB (by grind)
      obtain ⟨f,hf,hnew⟩ := exchange_into hB ha hn
      have hfx := (List.mem_cons.mp (hc B hB hI f hf)).resolve_left (by grind)
      exact (hm _ hnew (by grind)).trans (cost_exchange w hn hf.1 (hle f hfx))
    have hstep : greedyScan M I (e :: xs) = greedyScan M I xs := by simp [greedyScan,ha]
    rw [hstep]
    apply ih ht hi
    intro B hb h i hf
    apply (List.mem_cons.mp (hc B hb h i hf)).resolve_left
    rintro rfl
    exact ha (hb.indep.subset (by grind))

theorem greedyScan_empty_minimum (w : E → ℤ) (xs : List E)
    (hs : xs.Pairwise (fun i j ↦ w i ≤ w j)) (hc : ∀ i ∈ M.E, i ∈ xs) :
    M.IsBase (greedyScan M ∅ xs) ∧
    ∀ B, M.IsBase B → labelCost w (greedyScan M ∅ xs) ≤ labelCost w B := by
  obtain ⟨hb,_,hm⟩ := greedyScan_minimum w xs hs M.empty_indep
    (fun _ h _ i hi ↦ hc i (h.subset_ground hi.1))
  exact ⟨hb,fun B h ↦ hm B h (empty_subset B)⟩

end Applications.Matroid
