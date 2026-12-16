import Applications.Matroid.SignedComplement
import Applications.Matroid.Rescaling

/-! # Transport of signed complementary minors before taking projective classes -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Coefficients SignedComplement Equiv
variable {F G E D : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] {r s : ℕ}

theorem ext_injective {p q : PluckerCoordinates F E r}
    (h : ∀ b, Function.Injective b → p b = q b) : p = q := by
  ext b
  by_cases hb : Function.Injective b
  · exact h b hb
  exact (not_ne_iff.mp (mt p.injective_of_ne_zero hb)).trans
    (not_ne_iff.mp (mt q.injective_of_ne_zero hb)).symm

variable (p : PluckerCoordinates F E r) (a : (Fin r ⊕ Fin s) ≃ E)

/-- With the two blocks of the reference interchanged, even the global
sign cancels under double complementation. -/
theorem signedComplement_twice :
    (p.signedComplement a).signedComplement ((sumComm _ _).trans a) = p := by
  apply ext_injective
  intro b hb
  obtain ⟨d,rfl⟩ := complete_left a hb
  let w := sumComm (Fin s) (Fin r)
  change (p.signedComplement a).signedComplement (w.trans a) (w.trans d ∘ Sum.inr) = _
  rw [signedComplement_apply]
  change _ * p.signedComplement a (d ∘ Sum.inr) = _
  rw [signedComplement_apply,← mul_assoc]
  have he : orientation (F := F) (w.trans a) (w.trans d) = orientation a d := by
    unfold orientation
    exact congrArg InitialTract.signMap (Perm.sign_permCongr w.symm (d.trans a.symm))
  rw [he,orientation, ← map_mul, Int.units_mul_self, map_one, one_mul]

theorem signedComplement_scale (u : Fˣ) :
    (p.scale u).signedComplement a = (p.signedComplement a).scale u := by
  apply ext_injective
  intro c hc
  obtain ⟨d,rfl⟩ := complete_right a hc
  rw [signedComplement_apply,scale_apply,scale_apply,signedComplement_apply,mul_left_comm]

theorem signedComplement_map (f : Hom F G) :
    (p.map f).signedComplement a = (p.signedComplement a).map f := by
  apply ext_injective
  intro c hc
  obtain ⟨d,rfl⟩ := complete_right a hc
  rw [signedComplement_apply,map_apply,map_apply,signedComplement_apply,f.map_mul]
  unfold orientation
  rcases Int.units_eq_one_or (Perm.sign (d.trans a.symm)) with h | h <;>
    simp [h,InitialTract.signMap,f.map_epsilon]

theorem signedComplement_relabel (e : E ≃ D) :
    (p.relabel e).signedComplement (a.trans e) = (p.signedComplement a).relabel e := by
  apply ext_injective
  intro c hc
  obtain ⟨d,rfl⟩ := complete_right (a.trans e) hc
  rw [signedComplement_apply,relabel_apply,relabel_apply]
  change _ * p (d.trans e.symm ∘ Sum.inl) = p.signedComplement a (d.trans e.symm ∘ Sum.inr)
  rw [signedComplement_apply]
  rfl

theorem signedComplement_rescale [Fintype E] (t : E → Fˣ) :
    (p.rescale t).signedComplement a =
      ((p.signedComplement a).rescale t⁻¹).scale (∏ i, t i) := by
  apply ext_injective
  intro c hc
  obtain ⟨d,rfl⟩ := complete_right a hc
  rw [signedComplement_apply,rescale_apply,scale_apply,rescale_apply,signedComplement_apply,
    ← d.prod_comp t,Fintype.prod_sum_type]
  simp only [Function.comp_apply,Pi.inv_apply,Finset.prod_inv_distrib]
  conv_rhs => rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel_right]
  rw [mul_left_comm]

end Applications.Matroid.PluckerCoordinates
