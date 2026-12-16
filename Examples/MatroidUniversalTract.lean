import Applications.Matroid.FourPointUniversal
import Examples.MatroidFieldOrder

/-! # Specializations of the universal four-point configuration -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidUniversalTract
open Applications.Matroid Applications.Matroid.Coefficients
open FourPoint FourPoint.Universal

/-- The identity map gives the explicit strong configuration. -/
example : Universal.strong (Hom.id Carrier) = strongOrbit generators.realize.property := by
  rw [strong_apply, mapStrong_id]
  rfl

example (x : Parameter ℚ) :
    (Universal.field.symm x X, Universal.field.symm x Y) = (x.val, 1 - x.val) := by
  rw [field_apply, Equiv.apply_symm_apply]

/-- Composing the universal specialization with rational sign gives the earlier sign pair. -/
theorem rational_sign (x : Parameter ℚ) :
    pairEquiv ((SignTract.signMap ℚ).comp (Universal.field.symm x)) = signs x := by
  rw [natural]
  apply Subtype.ext
  have h := field_apply (Universal.field.symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [signs_val]
  change (SignTract.signMap ℚ (Universal.field.symm x X),
    SignTract.signMap ℚ (Universal.field.symm x Y)) = _
  rw [SignTract.signMap_apply, SignTract.signMap_apply,
    show Universal.field.symm x X = x.val from congrArg Prod.fst h,
    show Universal.field.symm x Y = 1 - x.val from congrArg Prod.snd h]

example : pairEquiv ((SignTract.signMap ℚ).comp (Universal.field.symm MatroidFourPoint.two)) =
    MatroidFourPointTract.mixed := by
  rw [rational_sign]
  exact Subtype.ext ((signs_right _).mpr (by norm_num [MatroidFourPoint.two]))

/-- There is exactly one specialization to Krasner. -/
example : Unique (Hom Carrier Krasner) where
  default := Krasner.support Carrier
  uniq f := by
    have h : Krasner.support Krasner = Hom.id Krasner := by
      ext a
      rcases Krasner.eq_zero_or_one a with rfl | rfl <;> simp
    exact (Hom.id_comp f).symm.trans (h ▸ support_comp f)

/-- In the initial tract even a triple with repeated values has too many nonzero terms. -/
theorem no_initial_tract_map : IsEmpty (Hom Carrier InitialTract.Carrier) := by
  constructor
  intro f
  obtain ⟨⟨x,y⟩, hx, hy, h⟩ := pairEquiv f
  have hc := SignedPairNull.nonzeroCount_le_two h
  change x ≠ 0 at hx
  change y ≠ 0 at hy
  simp [nonzeroCount_cons, hx, hy, InitialTract.tract_epsilon] at hc

end Examples.MatroidUniversalTract
