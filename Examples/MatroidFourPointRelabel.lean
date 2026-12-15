import Applications.Matroid.FourPointUnlabelled
import Examples.MatroidFourPointSymmetry

/-! # Ground stabilizers and unlabelled rational configurations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointRelabel
open Applications.Matroid Applications.Matroid.Coefficients Applications.Matroid.FourPoint
open MatroidFieldOrder MatroidFourPoint Equiv

theorem swap_image : matchingHom (swap 0 1) = reciprocal := matchingHom_adjacent 0

theorem swap_outside_kernel : swap 0 1 ∉ matchingHom.ker := by
  rw [MonoidHom.mem_ker, swap_image]
  decide

example : ¬ ∃ t : Fin 4 → Universal.Carrierˣ,
    t • StrongCoefficientMatroid.relabel (swap 0 1) Universal.generators.realize.val =
      Universal.generators.realize.val := by
  rw [universal_stabilizer]
  exact swap_outside_kernel

/-- An extra stabilizer appears at −1. -/
theorem special_stabilizer : ∃ t : Fin 4 → ℚˣ,
    t • StrongCoefficientMatroid.relabel (swap 0 1) (representative minusOne).val =
      (representative minusOne).val := by
  have h := (representative minusOne).property
  rw [strong_field_iff (uniform_strong_relabel _ h) h,
    strongEquiv_apply (uniform_strong_relabel _ h), strongEquiv_apply h,
    strongEquiv_relabel, swap_image, show reciprocal⁻¹ = reciprocal by decide]
  change some (transform reciprocal (strongEquiv (strongEquiv.symm minusOne))).val =
    some (strongEquiv (strongEquiv.symm minusOne)).val
  rw [Equiv.apply_symm_apply, MatroidFourPointSymmetry.reciprocal_fixes_minusOne.2]

example : ∃ e : Perm (Fin 4), ∃ t : Fin 4 → ℚˣ,
    t • StrongCoefficientMatroid.relabel e (representative two).val = (representative minusOne).val := by
  rw [field_unlabelled (representative two).property (representative minusOne).property]
  simp only [← strongEquiv_symm, Equiv.apply_symm_apply]
  norm_num [two, minusOne]

example : ¬ ∃ e : Perm (Fin 4), ∃ t : Fin 4 → ℚˣ,
    t • StrongCoefficientMatroid.relabel e (representative two).val = (representative three).val := by
  rw [field_unlabelled (representative two).property (representative three).property]
  simp only [← strongEquiv_symm, Equiv.apply_symm_apply]
  norm_num [two, three]

example (x : Parameter ℚ) :
    weakUnlabelledEquiv (Quotient.mk _ (weakEquiv.symm x)) =
      strongUnlabelledEquiv (Quotient.mk _ (strongEquiv.symm x)) := rfl

end Examples.MatroidFourPointRelabel
