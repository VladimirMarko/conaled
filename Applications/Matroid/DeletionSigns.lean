import Applications.Matroid.GrassmannPlucker

/-! # Signs of two deletions in a Grassmann–Plücker relation -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {n : ℕ} (p : PluckerCoordinates F E (n+1))

private def front (v : Fin (n+1) → E) (i : Fin (n+1)) : Fin (n+1) → E :=
  Fin.cons (v i) (v ∘ i.succAbove)

private theorem front_succ (v : Fin (n+1) → E) (i : Fin n) :
    front v i.succ = front v i.castSucc ∘ Equiv.swap 0 i.succ := by
  funext j
  cases j using Fin.cases with
  | zero => simp [front]
  | succ j =>
    by_cases h : j = i
    · subst j
      simp [front]
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun he ↦ h (Fin.succ_injective _ he))]
    rcases lt_or_gt_of_ne h with hl | hl
    · simp [front,Fin.succAbove_succ_of_le _ _ hl.le,Fin.succAbove_castSucc_of_lt _ _ hl]
    · simp [front,Fin.succAbove_succ_of_lt _ _ hl,Fin.succAbove_castSucc_of_le _ _ hl.le]

/-- Moving entry i to the front and retaining the order of all other
entries costs exactly i swaps. -/
theorem cons_delete (v : Fin (n+1) → E) (i : Fin (n+1)) :
    p (Fin.cons (v i) (v ∘ i.succAbove)) = Tract.epsilon ^ i.val * p v := by
  change p (front v i) = _
  induction i using Fin.induction with
  | zero =>
    have he : front v 0 = v := by
      funext j
      cases j using Fin.cases <;> simp [front]
    simp [he]
  | succ i ih =>
    rw [front_succ,p.swap _ _ _ (Fin.succ_ne_zero _).symm,ih,Fin.val_succ,
      Fin.val_castSucc,pow_succ',mul_assoc]

private theorem cons_swap (a : E) (y : Fin n → E) (i j : Fin n) :
    (Fin.cons a (y ∘ Equiv.swap i j) : Fin (n+1) → E) =
      (Fin.cons a y : Fin (n+1) → E) ∘ Equiv.swap i.succ j.succ := by
  funext k
  cases k using Fin.cases with
  | zero => simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
  | succ k =>
    simp [Equiv.swap_apply_def]
    split_ifs <;> simp

/-- Permuting a common tail changes both coordinates by the same factor. -/
theorem cons_cross (a b : E) (z : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    p (Fin.cons a z) * p (Fin.cons b (z ∘ σ)) =
      p (Fin.cons b z) * p (Fin.cons a (z ∘ σ)) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact mul_comm _ _
  | mul_swap σ i j hij ih =>
    have he : z ∘ ⇑(σ * Equiv.swap i j) = (z ∘ σ) ∘ Equiv.swap i j := rfl
    have hn := (Fin.succ_injective n).ne hij
    rw [he,cons_swap,cons_swap,p.swap _ _ _ hn,p.swap _ _ _ hn,
      mul_left_comm _ Tract.epsilon,ih,mul_left_comm]

/-- Deleting two positions in either order leaves the same ordered tail. -/
theorem double_delete (x : Fin (n+2) → E) {a b : Fin (n+1)} (hab : a ≤ b) :
    (x ∘ b.succ.succAbove) ∘ a.succAbove = (x ∘ a.castSucc.succAbove) ∘ b.succAbove := by
  funext k
  have h := Fin.succAbove_succAbove_succAbove_predAbove a.castSucc b k
  rw [Fin.succAbove_castSucc_of_le _ _ hab,Fin.predAbove_castSucc_of_le _ _ hab] at h
  exact congrArg x h

private theorem delete_factor (v : Fin (n+1) → E) (i : Fin (n+1)) :
    p v = Tract.epsilon ^ i.val * p (Fin.cons (v i) (v ∘ i.succAbove)) := by
  rw [cons_delete,← mul_assoc,← mul_pow,Tract.epsilon_mul_self,one_pow,one_mul]

/-- Two signed terms cancel if the compared products agree after bringing
the two distinguished labels to the front. -/
theorem relationTerms_pair (x : Fin (n+2) → E) (y : Fin n → E)
    {a b : Fin (n+1)} (hab : a ≤ b)
    (h : let z := (x ∘ a.castSucc.succAbove) ∘ b.succAbove
         p (Fin.cons (x b.succ) z) * p (Fin.cons (x a.castSucc) y) =
           p (Fin.cons (x a.castSucc) z) * p (Fin.cons (x b.succ) y)) :
    p.relationTerms x y b.succ = Tract.epsilon * p.relationTerms x y a.castSucc := by
  unfold relationTerms
  rw [delete_factor p (x ∘ b.succ.succAbove) a,delete_factor p (x ∘ a.castSucc.succAbove) b,
    double_delete x hab,Function.comp_apply,Function.comp_apply,
    Fin.succAbove_succ_of_le _ _ hab,Fin.succAbove_castSucc_of_le _ _ hab,
    Fin.val_succ,Fin.val_castSucc]
  simp only [← mul_assoc,← pow_add]
  dsimp only at h
  rw [show b.val+1+1+a.val = 1+(a.val+1+b.val) by omega,pow_add,pow_one]
  simp only [mul_assoc]
  rw [h]

end Applications.Matroid.PluckerCoordinates
