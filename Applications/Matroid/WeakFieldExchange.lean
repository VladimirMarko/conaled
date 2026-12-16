import Applications.Matroid.WeakFieldBasis

/-! # Comparing one three-term relation across weak field coordinates -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set
variable {k E : Type*} [Field k] {n : ℕ} {p q : PluckerCoordinates k E (n+1)}

private theorem vanish_cons (p : PluckerCoordinates k E (n+1)) {e : E} {w : Fin n → E}
    (he : e ∈ range w) : p (Fin.cons e w) = 0 := by
  obtain ⟨i,rfl⟩ := he
  apply p.repeated _ i.succ 0 (Fin.succ_ne_zero i)
  simp

private theorem near_cons {B : Set E} {w : Fin n → E} (hw : range w ⊆ B) (e : E) :
    (range (Fin.cons e w) \ B).ncard ≤ 1 := by
  have hs : range (Fin.cons e w) \ B ⊆ {e} := by
    rw [Fin.range_cons]
    exact fun a ha ↦ ha.1.resolve_right (fun h ↦ ha.2 (hw h))
  exact (ncard_le_ncard hs).trans (ncard_singleton _).le

private theorem near_delete {B : Set E} {x : Fin (n+1) → E} (hx : Function.Injective x)
    (hd : (range x \ B).ncard = 2) {e : E} (he : e ∈ B) {j : Fin (n+1)} (hj : x j ∉ B) :
    (range (Fin.cons e (x ∘ j.succAbove)) \ B).ncard ≤ 1 := by
  rw [Fin.range_cons, insert_sdiff_of_mem _ he, PluckerCoordinates.range_delete hx]
  rw [Set.sdiff_sdiff_comm, ncard_sdiff_singleton_of_mem (show x j ∈ range x \ B from ⟨mem_range_self j,hj⟩), hd]

/-- In the relation comparing x with a basis e :: w, every summand after
the leading term is zero or a product of two known coordinates. -/
private theorem tail_eq {B : Set E} (h : AgreeNear p q B)
    {x : Fin (n+1) → E} (hx : Function.Injective x) (hd : (range x \ B).ncard = 2)
    {e : E} (he : e ∈ B) (he' : e ∉ range x) {w : Fin n → E}
    (hw : range w = B \ {e}) (j : Fin (n+1)) :
    p.relationTerms (Fin.cons e x) w j.succ = q.relationTerms (Fin.cons e x) w j.succ := by
  simp only [PluckerCoordinates.relationTerms, Fin.cons_comp_succ_succAbove, Fin.cons_succ]
  by_cases hj : x j ∈ B
  · have hm : x j ∈ range w := by
      rw [hw]
      exact ⟨hj,fun heq ↦ he' ⟨j,heq⟩⟩
    rw [vanish_cons p hm, vanish_cons q hm, mul_zero, mul_zero]
  · have ha := h _ (near_delete hx hd he hj)
    have hb := h _ (near_cons (hw.subset.trans sdiff_subset) (x j))
    change _ * p (Fin.cons e (x ∘ j.succAbove)) * _ =
      _ * q (Fin.cons e (x ∘ j.succAbove)) * _
    rw [ha,hb]

private theorem relation_eq {B : Set E} (hp : p.ThreeTerm) (hq : q.ThreeTerm)
    (h : AgreeNear p q B) {x : Fin (n+1) → E} (hx : Function.Injective x)
    (hd : (range x \ B).ncard = 2) {e : E} (he : e ∈ B) (he' : e ∉ range x)
    {w : Fin n → E} (hw : range w = B \ {e}) (hn : p (Fin.cons e w) ≠ 0) :
    p x = q x := by
  have hcard : (range (Fin.cons e x) \ range w).ncard = 3 := by
    have hs : range (Fin.cons e x) \ range w = insert e (range x \ B) := by
      rw [Fin.range_cons, hw]
      ext
      simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
      tauto
    rw [hs, ncard_insert_of_notMem (fun h ↦ he' h.1) (finite_range x).sdiff, hd]
  have h₁ := hp _ _ hcard
  have h₂ := hq _ _ hcard
  change (∑ i, p.relationTerms (Fin.cons e x) w i) = 0 at h₁
  change (∑ i, q.relationTerms (Fin.cons e x) w i) = 0 at h₂
  have hs := h₁.trans h₂.symm
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (q.relationTerms (Fin.cons e x) w),
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ tail_eq h hx hd he he' hw j), add_left_inj] at hs
  have heq := h _ (near_cons (hw.subset.trans sdiff_subset) e)
  simp only [PluckerCoordinates.relationTerms, Fin.succAbove_zero, Fin.cons_comp_succ,
    Fin.cons_zero, ← heq] at hs
  exact mul_left_cancel₀ (pow_ne_zero _ Coefficients.Tract.epsilon_ne_zero)
    (mul_right_cancel₀ hn hs)

/-- Three-term relations alone extend agreement one step beyond the given data. -/
theorem AgreeNear.double {r : ℕ} {p q : PluckerCoordinates k E r} {B : Set E}
    (h : AgreeNear p q B) (hp : p.ThreeTerm) (hq : q.ThreeTerm) (hb : p.IsBase B)
    (x : Fin r → E) (hd : (range x \ B).ncard ≤ 2) : p x = q x := by
  by_cases hnear : (range x \ B).ncard ≤ 1
  · exact h x hnear
  by_cases hx : Function.Injective x
  case neg => rw [eq_of_not_injective p hx, eq_of_not_injective q hx]
  have he : (range x \ B).ncard = 2 := by omega
  have hn : ¬ B ⊆ range x := by
    intro hs
    have heq := eq_of_subset_of_ncard_le hs (by
      rw [hb.ncard, ncard_range_of_injective hx, Nat.card_fin])
    simp [heq] at he
  obtain ⟨e,heb,hex⟩ := not_subset.mp hn
  obtain ⟨b,rfl,hb⟩ := hb
  obtain ⟨i,rfl⟩ := heb
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hi := p.injective_of_ne_zero hb
    apply relation_eq hp hq h hx he (mem_range_self i) hex (PluckerCoordinates.range_delete hi i)
    exact cons_delete_nonzero p b hb i

theorem AgreeNear.exchange {r : ℕ} {p q : PluckerCoordinates k E r} {B : Set E}
    (h : AgreeNear p q B) (hp : p.ThreeTerm) (hq : q.ThreeTerm) (hb : p.IsBase B)
    (e f : E) : AgreeNear p q (insert f (B \ {e})) := by
  intro x hx
  apply h.double hp hq hb
  have hs : range x \ B ⊆ insert f (range x \ insert f (B \ {e})) := by
    intro a ha
    by_cases h : a = f
    · exact Or.inl h
    · exact Or.inr ⟨ha.1,fun he ↦ ha.2 (he.resolve_left h).1⟩
  exact (ncard_le_ncard hs ((finite_range x).sdiff.insert _)).trans
    ((ncard_insert_le _ _).trans (Nat.succ_le_succ hx))

end Applications.Matroid.FieldPlucker
