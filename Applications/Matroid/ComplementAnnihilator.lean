import Applications.Matroid.TractDuality
import Applications.Matroid.FieldDuality
import Applications.Matroid.WeakFieldRecovery

/-! # Signed complementary minors recover the dot-product annihilator -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open PluckerCoordinates SignedComplement Coefficients
variable {k E : Type*} [Field k] {r s : ℕ}

/-- In the two normalized charts, the off-basis blocks are negative
transposes of each other, even at a vanishing replacement. -/
theorem complementary_entries (p : PluckerCoordinates k E r)
    (a d : (Fin r ⊕ Fin s) ≃ E) (i : Fin r) (j : Fin s) :
    replacementChart (p.signedComplement a) (d ∘ Sum.inr) (d (Sum.inl i)) j =
      -replacementChart p (d ∘ Sum.inl) (d (Sum.inr j)) i := by
  simpa only [field_epsilon,neg_one_mul,replacementChart,Function.comp_apply] using p.signedComplement_update a d i j

variable [Fintype E]

/-- Complementary charts give annihilating row spaces using only the
alternating laws and a nonzero pivot. -/
theorem complementary_charts (p : PluckerCoordinates k E r)
    (a d : (Fin r ⊕ Fin s) ≃ E) (hb : p (d ∘ Sum.inl) ≠ 0) :
    rowSpace (replacementChart (p.signedComplement a) (d ∘ Sum.inr)) =
      dependencySpace (replacementChart p (d ∘ Sum.inl)) := by
  have hc : p.signedComplement a (d ∘ Sum.inr) ≠ 0 := by
    rw [signedComplement_apply]
    exact mul_ne_zero (orientation_ne_zero a d) hb
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (mem_dependencySpace _ _).mpr
    intro i
    rw [← d.sum_comp, Fintype.sum_sum_type]
    simp only [← Function.comp_apply (f := d) (g := Sum.inl),
      ← Function.comp_apply (f := d) (g := Sum.inr),
      replacementChart_basis p hb, replacementChart_basis _ hc]
    simp [ite_mul, mul_ite, complementary_entries]
  · rw [rowSpace_finrank _ (replacement_full _ hc),dependencySpace_finrank _ (replacement_full _ hb),
      ← Fintype.card_congr d]
    simp

theorem weakSubspaceEquiv_dual (P : WeakCoefficientMatroid k E r) :
    weakSubspaceEquiv P.dual = (weakSubspaceEquiv P).dual := by
  induction P using Quotient.inductionOn with
  | _ p =>
    obtain ⟨b,hb⟩ := p.val.nonzero
    let a : (Fin r ⊕ Fin (Fintype.card E - r)) ≃ E :=
      Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le p.val.rank_le_card])
    obtain ⟨d,rfl⟩ := complete_left a (p.val.injective_of_ne_zero hb)
    have hc : p.val.signedComplement a (d ∘ Sum.inr) ≠ 0 := by
      rw [signedComplement_apply]
      exact mul_ne_zero (orientation_ne_zero a d) hb
    have he := WeakCoefficientMatroid.castRank_dual_mk p.val p.property rfl a
    rw [WeakCoefficientMatroid.castRank_refl] at he
    change weakSubspaceEquiv (WeakCoefficientMatroid.mk p.val p.property).dual =
      (weakSubspaceEquiv (WeakCoefficientMatroid.mk p.val p.property)).dual
    rw [he,weakSubspaceEquiv_mk _ _ hc, weakSubspaceEquiv_mk _ _ hb]
    apply Subtype.ext
    rw [RankSubspace.dual_rowSubspace]
    exact complementary_charts _ _ _ hb

/-- Signed complementary minors and the existing field annihilator define
the same projective point, with both ranks computed by subtraction. -/
theorem tractDual_eq_dual (P : StrongCoefficientMatroid k E r) :
    P.dual = dual P := by
  apply (subspaceEquiv (k := k) (E := E) (r := Fintype.card E - r)).injective
  have h := weakSubspaceEquiv_dual P.toWeak
  rw [← StrongCoefficientMatroid.toWeak_dual] at h
  simp only [weakSubspaceEquiv,
    Equiv.trans_apply,weakStrongEquiv_toWeak] at h
  exact h.trans (toSubspace_dual P).symm

/-- Any coefficient image of an annihilator is the dual of the image,
even if the coefficient map identifies distinct field elements. -/
theorem image_dual {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
    (f : Hom k F) (P : StrongCoefficientMatroid k E r) :
    StrongCoefficientMatroid.map f (dual P) = (StrongCoefficientMatroid.map f P).dual := by
  rw [← tractDual_eq_dual, StrongCoefficientMatroid.dual_map]

end Applications.Matroid.FieldPlucker
