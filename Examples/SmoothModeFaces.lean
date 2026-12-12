import SquareKit.Internal.Cubical.SmoothModeFaces
import Examples.SmoothModeWords
import Examples.SmoothTinyInterval

/-! The boundary remains proper after going to points and back. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothModeFaces
open CategoryTheory SquareKit.Cubical Presheaf SmoothModes Mode Points
open SmoothModeWords SmoothTinyInterval

abbrev boundary : (times mixed).obj ((fixed mixed).obj terminal.{0}) ⟶
    (fixed mixed).obj faceContext := (fixed mixed).map edge

example : ¬ Cofibration.Full
    ((Mode.quantify (X := (action roundTrip).inverseImage.obj ((fixed mixed).obj terminal))
      (timed roundTrip (P := (fixed mixed).obj terminal) boundary)).app here) zero := by
  erw [quantify_change]
  exact Bool.false_ne_true

example (b : Bool) : Cofibration.Full
    ((endpoint ((fixed mixed).obj terminal) b ≫
      timed roundTrip (P := (fixed mixed).obj terminal) boundary).app here) zero := by
  cases b <;> rfl
end Examples.SmoothModeFaces
