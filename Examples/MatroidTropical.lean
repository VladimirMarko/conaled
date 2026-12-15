import Applications.Matroid.TropicalValuation
import Examples.MatroidFourPoint
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! # Tropical relations and a field representation -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidTropical
open Applications.Matroid Applications.Matroid.Coefficients MatroidRescaling

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem empty_null : IsNull (0 : Multiset (TropicalValue Γ)) := null_empty

theorem zeros_null : IsNull (0 ::ₘ 0 ::ₘ 0 : Multiset (TropicalValue Γ)) := by
  simp only [null_zero_cons, null_empty]

theorem repeated_maximum (a b : TropicalValue Γ) (h : a < b) :
    IsNull (a ::ₘ b ::ₘ b ::ₘ 0 : Multiset (TropicalValue Γ)) := by
  rw [TropicalValue.null_iff]
  right
  simp [sup_eq_right.mpr h.le, h.ne.symm]

theorem unique_maximum (a b : TropicalValue Γ) (h : a < b) :
    ¬ IsNull (a ::ₘ a ::ₘ b ::ₘ 0 : Multiset (TropicalValue Γ)) := by
  rw [TropicalValue.null_iff]
  have hb := (zero_le.trans_lt h).ne'
  simp [sup_eq_right.mpr h.le, h.ne, h.ne.symm, hb]

theorem uniform_pushforward (v : Valuation ℚ Γ) :
    FourPoint.Uniform (StrongCoefficientMatroid.map (TropicalValue.ofValuation v) (four 2)).native := by
  rw [StrongCoefficientMatroid.native_map]
  exact MatroidFourPoint.two_uniform

/-- For parameter p the p-adic image has cross ratio of value exp(−1). -/
theorem padic_crossRatio (p : ℕ) [Fact p.Prime] :
    (StrongCoefficientMatroid.map (TropicalValue.ofValuation (Rat.padicValuation p))
      (four p)).crossRatio 0 1 2 3 = some (TropicalValue.ofValue (WithZero.exp (-1 : ℤ))) := by
  rw [StrongCoefficientMatroid.crossRatio_map, four_ratio, Option.map_some,
    TropicalValue.ofValuation_apply, Rat.padicValuation_self]

end Examples.MatroidTropical
