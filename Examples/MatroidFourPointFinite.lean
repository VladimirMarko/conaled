import Applications.Matroid.FourPointFinite
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Four-point counts over prime fields and the field of four elements -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointFinite
open Applications.Matroid.FourPoint

theorem orbits_two : Nat.card (Unlabelled (ZMod 2)) = 0 := by
  have h := count_orbits (ZMod 2)
  simp [swapCount, cycleCount,
    show (2 : ZMod 2) = 0 by decide, show (3 : ZMod 2) ≠ 0 by decide] at h
  omega

theorem orbits_three : Nat.card (Unlabelled (ZMod 3)) = 1 := by
  have h := count_orbits (ZMod 3)
  simp [swapCount, cycleCount,
    show (2 : ZMod 3) ≠ 0 by decide, show (3 : ZMod 3) = 0 by decide] at h
  omega

theorem orbits_four : Nat.card (Unlabelled (GaloisField 2 2)) = 1 := by
  have h := count_orbits (GaloisField 2 2)
  have h2 : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : GaloisField 2 2) ≠ 0 := by
    rw [show (3 : GaloisField 2 2) = 2 + 1 by norm_num, h2]
    simp
  simp [GaloisField.card 2 2 (by decide), swapCount, cycleCount, h2, h3] at h
  omega

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem orbits_eleven : Nat.card (Unlabelled (ZMod 11)) = 2 := by
  have h := count_orbits (ZMod 11)
  simp [swapCount, cycleCount,
    show (2 : ZMod 11) ≠ 0 by decide, show (3 : ZMod 11) ≠ 0 by decide] at h
  omega

theorem invariant_count_thirteen : Nat.card (Set.range (unlabelledInvariant (K := ZMod 13))) = 3 := by
  have h := count_invariants (ZMod 13)
  rw [Nat.card_coe_set_eq]
  simp [swapCount, cycleCount,
    show (2 : ZMod 13) ≠ 0 by decide, show (3 : ZMod 13) ≠ 0 by decide] at h
  omega

end Examples.MatroidFourPointFinite
