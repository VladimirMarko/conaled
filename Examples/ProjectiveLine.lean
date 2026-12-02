import Applications.AlgebraicGeometry.ProjectiveLineDependent
import Mathlib.Data.ZMod.Basic

/-! Ordinary projective-line interpretation over integral, characteristic-two and nonreduced bases. -/
noncomputable section
open CategoryTheory AlgebraicGeometry OrdinaryProjectiveLine
open SquareKit

namespace Examples.ProjectiveLine

local instance : Fact (1 < 4) := ⟨by decide⟩

example : ¬ IsAffine (projectiveLine ℤ) := not_isAffine ℤ

/-- Characteristic two does not turn the chart exchange into the identity. -/
example : swap (ZMod 2) ≠ 𝟙 _ := swap_ne_id (ZMod 2)

/-- The same construction works over a base with nonzero nilpotents. -/
example : (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ^ 2 = 0 := by decide
example : ¬ IsAffine (projectiveLine (ZMod 4)) := not_isAffine (ZMod 4)

example : recoveredFiberSwap (ZMod 2) ≠ 𝟙 _ := recoveredFiberSwap_ne_id (ZMod 2)

example : gluedSwap (ZMod 4) = ULift.up (swapOver (ZMod 4)) := gluedSwap_eq (ZMod 4)

/-- Evaluation of the interpreted lambda returns the geometric graph at its argument. -/
example : SheafCompiler.closed.uncurry (sourceLambda ℤ) =
    SheafRelation.snd (represented ℤ) (represented ℤ) ≫ sourceGraph ℤ :=
  sourceLambda_evaluation ℤ

example : diagonalSection ℤ ≫ fiberSwap ℤ = graphSection ℤ := diagonal_fiberSwap ℤ

example : recoveredFiberSwap ℤ ≫ (displayRecovery ℤ).hom =
    (displayRecovery ℤ).hom ≫ fiberSwap ℤ := fiberSwap_recovery ℤ

end Examples.ProjectiveLine
