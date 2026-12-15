import Applications.Matroid.FourPointImage
import Examples.MatroidFourPointRelabel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Checking the invariant at special parameters and in small characteristics -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointInvariant
open Applications.Matroid.FourPoint MatroidFourPoint MatroidFieldOrder

theorem invariant_minusOne : invariant minusOne = 27/4 := by norm_num [invariant, minusOne]

theorem invariant_minusOne_eq_two : invariant minusOne = invariant two := by norm_num [invariant, minusOne, two]

theorem invariant_two_ne_three : invariant two ≠ invariant three := by norm_num [invariant, two, three]

/-- In characteristic three there is one admissible parameter over the prime field. -/
theorem range_three : Set.range (unlabelledInvariant (K := ZMod 3)) = {0} := by
  have h₂ : invariant (⟨(2 : ZMod 3), by decide⟩) = 0 := by
    simp only [invariant, show (2 : ZMod 3)^2 - 2 + 1 = 0 by decide, zero_pow (by decide : 3 ≠ 0), zero_div]
  ext a
  rw [mem_range_unlabelledInvariant, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨⟨x,hx,h1⟩,_,rfl⟩ := (root_iff _ _).mp h
    fin_cases x
    · exact False.elim (hx rfl)
    · exact False.elim (h1 rfl)
    · change invariant (⟨(2 : ZMod 3), by decide⟩) = 0
      exact h₂
  · rintro rfl
    exact ⟨2, (root_iff _ _).mpr ⟨⟨2,by decide⟩,rfl,h₂⟩⟩

theorem not_surjective_three : ¬ Function.Surjective (unlabelledInvariant (K := ZMod 3)) := not_surjective_of_finite

variable {K : Type*} [Field K]

/-- The scaled expression retains separation when 2 is invertible. -/
theorem scaled_iff [NeZero (2 : K)] (o p : Unlabelled K) :
    256 * unlabelledInvariant o = 256 * unlabelledInvariant p ↔ o = p := by
  have h : (256 : K) ≠ 0 := by
    rw [show (256 : K) = 2^8 by norm_num]
    exact pow_ne_zero _ (NeZero.ne _)
  rw [mul_right_inj' h, unlabelledInvariant_injective.eq_iff]

/-- Over a characteristic-two algebraic closure the two fibers exist and remain distinct. -/
theorem scaling_loses_information [CharP K 2] [IsAlgClosed K] :
    ∃ o p : Unlabelled K, unlabelledInvariant o ≠ unlabelledInvariant p ∧
      256 * unlabelledInvariant o = 256 * unlabelledInvariant p := by
  obtain ⟨o,ho⟩ := unlabelledInvariant_surjective (0 : K)
  obtain ⟨p,hp⟩ := unlabelledInvariant_surjective (1 : K)
  have hz : (256 : K) = 0 := by
    rw [show (256 : K) = 2^8 by norm_num, CharTwo.two_eq_zero]
    simp
  exact ⟨o,p, by simp [ho,hp,hz]⟩

theorem scaling_collision_binary_closure : ∃ o p : Unlabelled (AlgebraicClosure (ZMod 2)),
    unlabelledInvariant o ≠ unlabelledInvariant p ∧
    256 * unlabelledInvariant o = 256 * unlabelledInvariant p :=
  scaling_loses_information

end Examples.MatroidFourPointInvariant
