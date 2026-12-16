import Applications.Matroid.WeakFieldBasis
import Applications.Matroid.BasisReachability

/-! # Projective equality by normalized basis replacements over a tract -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Coefficients Set FieldPlucker
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r : ℕ} {p q : PluckerCoordinates F E r}

private theorem agree_along_path {b : Fin r → E} (he : p b = q b)
    (hu : ∀ c, p c ≠ 0 → p c = q c → ∀ i e, p (Function.update c i e) = q (Function.update c i e))
    {D : Set E} (path : BasisPath p.IsBase (range b) D) :
    ∀ x, range x = D → p x = q x := by
  induction path with
  | refl => exact fun _ h ↦ eq_of_range_subset he h.subset
  | @step C path i e hi _ _ ih =>
    obtain ⟨c,rfl,hc⟩ := path.finish
    have h := ih c rfl
    intro x hx
    apply agreeNear_of_update hc h (hu c hc h) x
    apply (ncard_le_ncard (t := {e}) ?_).trans (ncard_singleton e).le
    rw [hx]
    grind

/-- A common support and all normalized single replacements suffice.
Only the first support must satisfy basis exchange. -/
theorem scalarEquivalent_iff_ratios (hp : _root_.Matroid.ExchangeProperty p.IsBase) :
    p.ScalarEquivalent q ↔
      (∀ b, p b ≠ 0 ↔ q b ≠ 0) ∧
      ∀ b, p b ≠ 0 → ∀ i e,
        p (Function.update b i e) / p b = q (Function.update b i e) / q b := by
  constructor
  · rintro ⟨u,rfl⟩
    simp [u.ne_zero,mul_div_mul_left]
  rintro ⟨hs,hu⟩
  obtain ⟨b,hb⟩ := p.nonzero
  have hb' := (hs b).mp hb
  let u := Units.mk0 (p b / q b) (div_ne_zero hb hb')
  refine ⟨u,?_⟩
  have he : p b = q.scale u b := (div_mul_cancel₀ _ hb').symm
  have step (c) (hc : p c ≠ 0) (hec : p c = q.scale u c) (i) (e) :
      p (Function.update c i e) = q.scale u (Function.update c i e) := by
    have h := hu c hc i e
    rw [← mul_div_mul_left (q (Function.update c i e)) (q c) u.ne_zero,← scale_apply,← scale_apply] at h
    rwa [← hec,div_left_inj' hc] at h
  ext x
  by_cases hx : p x ≠ 0
  · exact agree_along_path he step
      (BasisPath.of_exchange hp ((p.isBase_range b).mpr hb) ((p.isBase_range x).mpr hx)
        (finite_range b)) x rfl
  have hz := mt (hs x).mpr hx
  simp [not_ne_iff.mp hx,not_ne_iff.mp hz]

end Applications.Matroid.PluckerCoordinates
