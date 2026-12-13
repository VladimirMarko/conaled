import Applications.Orbifolds.WeilFifteen
import Mathlib.Data.ZMod.Basic

/-! The overlap survives coefficient reduction even when the scalar units fail. -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.WeilFifteen

open Orbifolds.WeilFifteen MvPolynomial

example (p q : WeilAlgebra ℤ) :
    changeRing (Int.castRingHom (ZMod 2)) (p * q) =
      changeRing (Int.castRingHom (ZMod 2)) p * changeRing (Int.castRingHom (ZMod 2)) q :=
  map_mul _ _ _

example : changeRing (Int.castRingHom (ZMod 2)) (proj ℤ (C 2)) = 0 := by
  rw [change_proj, map_C, show Int.castRingHom (ZMod 2) 2 = 0 by decide, map_zero, map_zero]

example : proj ℤ (C 2) ≠ 0 := by
  intro h
  have e := augmentation_constant ℤ 2
  rw [h, map_zero] at e
  exact absurd e (by decide)

example : encode (ZMod 2) (changeRing (Int.castRingHom (ZMod 2)) (proj ℤ (term ℤ 4 0))) =
    Finsupp.single (.inl 5) 1 := by
  rw [change_proj, map_term, fourth, map_neg]
  change -encode _ (proj _ (basisTerm _ (.inl 5))) = _
  rw [encode_basis, ← Finsupp.single_neg, show -(1 : ZMod 2) = 1 by decide]

example : encode (ZMod 3) (changeRing (Int.castRingHom (ZMod 3)) (proj ℤ (term ℤ 1 4))) =
    Finsupp.single (.inl 5) 1 := by
  rw [encode_change, overlap]
  change Finsupp.mapRange _ _ (encode ℤ (proj ℤ (basisTerm ℤ (.inl 5)))) = _
  rw [encode_basis, Finsupp.mapRange_single, map_one]

example : Module.finrank (ZMod 3) (WeilAlgebra (ZMod 3)) = 15 := rank_fifteen _

end Examples.WeilFifteen
