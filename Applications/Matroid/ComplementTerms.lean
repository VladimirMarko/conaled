import Applications.Matroid.SignedComplement

/-! # Matching Plücker terms on complementary indexing sets -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates.SignedComplement
open Coefficients Equiv
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r s : ℕ}

/-- Move the head of the first block to the head of the second. -/
def shift (m n : ℕ) : (Fin (m+1) ⊕ Fin n) ≃ (Fin m ⊕ Fin (n+1)) where
  toFun := Sum.elim (Fin.cases (Sum.inr 0) Sum.inl) (fun i => Sum.inr i.succ)
  invFun := Sum.elim (fun i => Sum.inl i.succ) (Fin.cases (Sum.inl 0) Sum.inr)
  left_inv := by
    rintro (i|i)
    · cases i using Fin.cases <;> simp
    · simp
  right_inv := by
    rintro (i|i)
    · simp
    · cases i using Fin.cases <;> simp

private theorem orientation_shuffle {I : Type} [DecidableEq I] [Fintype I]
    (a : (Fin r ⊕ Fin s) ≃ E) (f : (Fin r ⊕ Fin s) ≃ I) (d : I ≃ E) (σ : Perm I) :
    orientation (F := F) a (f.trans (σ.trans d)) =
      orientation a (f.trans d) * InitialTract.signMap (Perm.sign σ) := by
  have h : f.trans (σ.trans d) = (f.symm.permCongr σ).trans (f.trans d) := by
    ext i
    simp
  rw [h,orientation_trans,Perm.sign_permCongr]

variable (p : PluckerCoordinates F E (r+1)) (a : (Fin (r+1) ⊕ Fin (s+1)) ≃ E)
  (d : (Fin r ⊕ Fin (s+2)) ≃ E) (e : (Fin (r+2) ⊕ Fin s) ≃ E)

private theorem deletion (i : Fin (s+2)) :
    p.signedComplement a ((d ∘ Sum.inr) ∘ i.succAbove) =
      orientation a ((shift r (s+1)).trans d) * Tract.epsilon ^ i.val *
        p (Fin.cons (d (Sum.inr i)) (d ∘ Sum.inl)) := by
  let σ := (1 : Perm (Fin r)).sumCongr i.cycleRange⁻¹
  let b := (shift r (s+1)).trans (σ.trans d)
  have hl : b ∘ Sum.inl = Fin.cons (d (Sum.inr i)) (d ∘ Sum.inl) := by
    funext k
    cases k using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      change d (Sum.inr (i.cycleRange.symm 0)) = _
      rw [Fin.cycleRange_symm_zero]
    | succ k => rw [Fin.cons_succ]; rfl
  have hr : b ∘ Sum.inr = (d ∘ Sum.inr) ∘ i.succAbove := by
    funext k
    change d (Sum.inr (i.cycleRange.symm k.succ)) = _
    rw [Fin.cycleRange_symm_succ]
    rfl
  rw [← hr,signedComplement_apply,hl]
  unfold b σ
  rw [orientation_shuffle,Perm.sign_sumCongr,Perm.sign_one,one_mul,Perm.sign_inv,
    Fin.sign_cycleRange,map_pow,show InitialTract.signMap (F := F) (-1) = Tract.epsilon from
      InitialTract.evaluateMonoid_epsilon]

/-- Inserting a long-tuple label into the complementary tail recovers
the signed deletion coordinate up to one fixed orientation. -/
theorem insertion (j : Fin (r+2)) :
    p.signedComplement a (Fin.cons (e (Sum.inl j)) (e ∘ Sum.inr)) =
      orientation a ((shift (r+1) s).symm.trans e) * Tract.epsilon ^ j.val *
        p ((e ∘ Sum.inl) ∘ j.succAbove) := by
  let σ := (j.cycleRange⁻¹).sumCongr (1 : Perm (Fin s))
  let b := (shift (r+1) s).symm.trans (σ.trans e)
  have hl : b ∘ Sum.inl = (e ∘ Sum.inl) ∘ j.succAbove := by
    funext k
    change e (Sum.inl (j.cycleRange.symm k.succ)) = _
    rw [Fin.cycleRange_symm_succ]
    rfl
  have hr : b ∘ Sum.inr = Fin.cons (e (Sum.inl j)) (e ∘ Sum.inr) := by
    funext k
    cases k using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      change e (Sum.inl (j.cycleRange.symm 0)) = _
      rw [Fin.cycleRange_symm_zero]
    | succ k => rw [Fin.cons_succ]; rfl
  rw [← hr,signedComplement_apply,hl]
  unfold b σ
  rw [orientation_shuffle,Perm.sign_sumCongr,Perm.sign_one,mul_one,Perm.sign_inv,
    Fin.sign_cycleRange,map_pow,show InitialTract.signMap (F := F) (-1) = Tract.epsilon from
      InitialTract.evaluateMonoid_epsilon]

/-- The two fixed block transfers account for the entire common unit,
including for relations with no nonzero terms. -/
theorem matching_terms :
    ∃ u : Fˣ, ∀ i j, d (Sum.inr i) = e (Sum.inl j) →
      (p.signedComplement a).relationTerms (d ∘ Sum.inr) (e ∘ Sum.inr) i =
        u.val * p.relationTerms (e ∘ Sum.inl) (d ∘ Sum.inl) j := by
  refine ⟨Units.mk0 (orientation a ((shift r (s+1)).trans d) *
    orientation a ((shift (r+1) s).symm.trans e))
    (mul_ne_zero (orientation_ne_zero _ _) (orientation_ne_zero _ _)), ?_⟩
  intro i j hij
  have hc : (Tract.epsilon (F := F)) ^ i.val * Tract.epsilon ^ i.val = 1 := by
    rw [← mul_pow, Tract.epsilon_mul_self,one_pow]
  simp only [relationTerms, Function.comp_apply, deletion, hij, insertion, Units.val_mk0, pow_succ]
  conv_lhs => rw [show ∀ x y z w t : F, x * y * (z * x * w) * t = x * x * (y * z * w * t)
    from fun _ _ _ _ _ => by ac_rfl, hc, one_mul]
  ac_rfl

end Applications.Matroid.PluckerCoordinates.SignedComplement
