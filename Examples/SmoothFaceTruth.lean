import SquareKit.Internal.Cubical.SmoothFaceTruth
import Examples.SmoothTinyInterval

/-! A variable face becomes true on restriction. Test the classifier
on the actual domain of a tube, including after exchange. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothFaceTruth
open CategoryTheory SquareKit.Cubical Presheaf SmoothModes Points SmoothTinyInterval
abbrev boundary := Extent.fromMap (P := δ (total (interval terminal.{0})))
  (constantMode.inverseImage.map edge)

example (b : Bool) :
    (boundary.reindex (constantMode.inverseImage.map (endpointSub terminal b))).Full := by
  intro X I x
  cases b <;> rfl

example (m : Mode) (p : Quiver.Path m Mode.mixed) :=
  Mode.change_square p (f := Cofibration.top terminal)
    (P := δ (total (interval terminal.{0}))) (Q := boundary.part) boundary.truth
end Examples.SmoothFaceTruth
