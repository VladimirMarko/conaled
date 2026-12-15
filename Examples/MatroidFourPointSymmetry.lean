import Applications.Matroid.FourPointSubstitution
import Examples.MatroidUniversalTract

/-! # Faithful universal substitutions and special fibers -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointSymmetry
open Applications.Matroid Applications.Matroid.Coefficients Applications.Matroid.FourPoint
open FourPoint.Universal MatroidFieldOrder

theorem reciprocal_fixes_minusOne : endEquiv reciprocal X ≠ Hom.id Carrier X ∧ transform reciprocal minusOne = minusOne := by
  constructor
  · intro h
    have he := determined_by_X _ _ h
    rw [← endEquiv_one] at he
    exact endEquiv.injective.ne (by decide) he
  · apply Subtype.ext
    rw [transform_reciprocal]
    norm_num [minusOne]

example : Set.range (fun σ ↦ (transform σ minusOne).val) = {(-1 : ℚ), 2, 1/2} := by
  rw [transform_range]
  ext y
  norm_num [minusOne]

example : (MatroidFourPointTract.positive.permute reciprocal) =
    MatroidFourPointTract.mixed := by
  apply Subtype.ext
  simp only [NullPair.permute_reciprocal, SignTract.epsilon]
  rfl

example : onWeak exchange (Universal.weak (Krasner.support Carrier)) =
    Universal.weak (Krasner.support Carrier) := by
  rw [← weak_precompose, support_comp]

end Examples.MatroidFourPointSymmetry
