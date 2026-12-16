import Applications.Matroid.FourPointValuedInvariant
import Examples.MatroidFourPointTropical

/-! # Invariant valuations on and off the tropical center -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointValuedInvariant
open Applications.Matroid.FourPoint Applications.Matroid.Coefficients.TropicalValue
open Applications.Matroid.FourPoint.Tropical MatroidFourPoint WithZero

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def orbit (x : Parameter ℚ) : Unlabelled ℚ :=
  Quotient.mk (substitutionRel _) (parameterEquiv.symm x)

private theorem seven_two : Rat.padicValuation 7 (2 : ℚ) = 1 := by
  exact_mod_cast (Int.padicValuation_eq_one_iff (p := 7) (x := 2)).mpr (by decide)

private theorem seven_three : Rat.padicValuation 7 (3 : ℚ) = 1 := by
  exact_mod_cast (Int.padicValuation_eq_one_iff (p := 7) (x := 3)).mpr (by decide)

theorem value_two :
    Rat.padicValuation 7 (unlabelledInvariant (orbit two)) = 1 := by
  rw [orbit, invariant_mk, invariant_of_units _ _ seven_two (by
    norm_num [two])]
  rw [show two.val ^ 2 - two.val + 1 = 3 by norm_num [two], seven_three, one_pow]

theorem value_three :
    Rat.padicValuation 7 (unlabelledInvariant (orbit three)) < 1 := by
  rw [orbit, invariant_mk, invariant_of_units _ _ seven_three (by
    rw [show 1 - three.val = -2 by norm_num [three], Valuation.map_neg, seven_two])]
  rw [show three.val ^ 2 - three.val + 1 = (↑(7 : ℕ) : ℚ) by norm_num [three],
    Rat.padicValuation_self, pow_lt_one_iff_of_nonneg zero_le (by decide), exp_lt_one_iff]
  decide

theorem same_center :
    mapUnlabelled (ofValuation (Rat.padicValuation 7)) (orbit two) =
      mapUnlabelled (ofValuation (Rat.padicValuation 7)) (orbit three) ∧
    (imageRadius (Rat.padicValuation 7) (orbit two)).val = 1 := by
  rw [image_eq_iff, center_iff, value_two, max_self, max_eq_left value_three.le]
  exact ⟨rfl,le_rfl⟩

theorem binary_off_center :
    1 < Rat.padicValuation 2 (unlabelledInvariant (orbit two)) := by
  have ht : Rat.padicValuation 2 two.val = exp (-1) := by
    simpa [two] using Rat.padicValuation_self 2
  have h : Rat.padicValuation 2 two.val < 1 := by rw [ht,exp_lt_one_iff]; decide
  rw [orbit, invariant_mk, invariant_of_lt _ _ h]
  exact one_lt_pow₀ ((one_lt_inv₀ (by rw [ht]; exact exp_pos)).mpr h) (by decide)

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  (x : Parameter K) (hx : v x.val = 1) (hy : v (1 - x.val) = 1)

theorem ternary_drop [CharP (IsLocalRing.ResidueField v.valuationSubring) 3] :
    v (invariant x) < 1 ↔ (reduction v x hx hy).val = -1 := by
  rw [invariant_lt_iff v x hx hy, equianharmonic_char_three]

theorem binary_drop [CharP (IsLocalRing.ResidueField v.valuationSubring) 2] :
    v (invariant x) < 1 ↔ IsPrimitiveRoot (reduction v x hx hy).val 3 := by
  have h : (3 : IsLocalRing.ResidueField v.valuationSubring) = 1 := by
    have he : (2 : IsLocalRing.ResidueField v.valuationSubring) = 0 := CharTwo.two_eq_zero
    linear_combination he
  have : NeZero (3 : IsLocalRing.ResidueField v.valuationSubring) := ⟨h.symm ▸ one_ne_zero⟩
  rw [invariant_lt_iff v x hx hy, equianharmonic_primitive, CharTwo.neg_eq]

end Examples.MatroidFourPointValuedInvariant
