import SquareKit.Internal.Cubical.SmoothQuantify
import SquareKit.Internal.Cubical.IntervalSquare

/-! Checking endpoints alone accepts the boundary face. -/
set_option warningAsError true
set_option autoImplicit false
namespace Examples.SmoothTinyInterval
open CategoryTheory Opposite SquareKit.Cubical Presheaf SmoothModes Points
open SmoothModes.Interval

abbrev zero := terminal.{0}.elementsMk (op (⟨0⟩ : Cube)) PUnit.unit
abbrev edge := (intervalFace terminal.{0} false).join (intervalFace terminal true)

example (b : Bool) : edge.Full ((endpointSub terminal b).mapElements.obj zero) := by
  cases b <;> rfl

example : ¬ Cofibration.Full ((quantify (P := δ terminal)
    (constantMode.inverseImage.map edge)).app here) zero := by
  exact Bool.false_ne_true
end Examples.SmoothTinyInterval
