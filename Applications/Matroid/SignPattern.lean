import Applications.Matroid.PositiveSupport
import Applications.Matroid.FieldOrder

/-! # Obstructions to a prescribed sign pattern, including zeros -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set Coefficients.SignTract
variable {E k : Type*} [Field k] (X : E → SignType)

/-- The first copy orients the coordinate, the second enforces the
opposite inequality precisely at prescribed zeros. -/
private def inequalities : (E → k) →ₗ[k] (E ⊕ E → k) where
  toFun x := Sum.elim (fun i ↦ if X i = -1 then -x i else x i)
    (fun i ↦ if X i = 0 then -x i else 0)
  map_add' x y := by
    funext i
    cases i <;> simp only [Pi.add_apply,Sum.elim_inl,Sum.elim_inr] <;> split <;> simp [add_comm]
  map_smul' a x := by
    funext i
    cases i <;> simp only [Pi.smul_apply,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply] <;>
      split <;> simp

private def pull (z : E ⊕ E → k) (i : E) : k :=
  (if X i = -1 then -z (.inl i) else z (.inl i)) -
    (if X i = 0 then z (.inr i) else 0)

variable [Fintype E]
private theorem dot_pull (x : E → k) (z : E ⊕ E → k) :
    dotProduct x (pull X z) = dotProduct (inequalities X x) z := by
  rw [dotProduct,dotProduct,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : X i <;> simp [pull,inequalities,h,mul_add,sub_eq_add_neg]

variable [LinearOrder k] [IsStrictOrderedRing k]

omit [Fintype E] in
private theorem signs_of_inequalities (x : E → k) (hn : 0 ≤ inequalities X x)
    (hp : ∀ j ∈ Sum.inl '' support X, 0 < inequalities X x j) :
    ∀ i, signMap k (x i) = X i := by
  intro i
  rw [signMap_apply]
  by_cases hi : X i = 0
  · have ha := hn (.inl i)
    have hb := hn (.inr i)
    simp [inequalities,hi] at ha hb
    rw [hi,sign_eq_zero_iff]
    exact le_antisymm hb ha
  have h := hp _ ⟨i,hi,rfl⟩
  cases he : X i <;> simp [inequalities,he,sign_eq_neg_one_iff,sign_eq_one_iff] at hi h ⊢ <;>
    assumption

omit [Fintype E] in
private theorem pull_product {z : E ⊕ E → k} (i : E) :
    X i * signMap k (pull X z i) = if X i = 0 then 0 else signMap k (z (.inl i)) := by
  cases h : X i <;> simp [pull,h,signMap_apply,Left.sign_neg]

/-- Failure has an annihilator certificate agreeing with the pattern
where both are nonzero, and meeting its support at least once. -/
theorem sign_obstruction (W : Submodule k (E → k))
    (h : ¬ ∃ x ∈ W, ∀ i, signMap k (x i) = X i) :
    ∃ y ∈ W.orthogonalBilin (dotProductBilin k k),
      (∃ i, X i * signMap k (y i) = 1) ∧ ∀ i, X i * signMap k (y i) ≠ -1 := by
  let U := W.map (inequalities X)
  have hs : ¬ Sum.inl '' support X ⊆ positiveSupport U := by
    intro hs
    obtain ⟨_,⟨x,hx,rfl⟩,hn,hp⟩ := (simultaneous_positive U (toFinite _)).mp hs
    exact h ⟨x,hx,signs_of_inequalities X x hn hp⟩
  obtain ⟨_,⟨i,hi,rfl⟩,hne⟩ := Set.not_subset.mp hs
  obtain ⟨z,hz,hn,hp⟩ := (iff_not_comm.mp (positive_alternative U (.inl i))).mpr hne
  refine ⟨pull X z,?_,⟨i,?_⟩,?_⟩
  · intro x hx
    change dotProduct x _ = 0
    rw [dot_pull]
    exact hz _ ⟨x,hx,rfl⟩
  · rw [pull_product X,ite_eq_right (mem_support.mp hi),signMap_apply,sign_eq_one_iff]
    exact hp
  intro j
  rw [pull_product X]
  split
  · decide
  rw [signMap_apply,ne_eq,sign_eq_neg_one_iff]
  exact (hn _).not_gt

end Applications.Matroid.FieldPlucker
