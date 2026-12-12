import SquareKit.Internal.Cubical.SmoothPointCode
import SquareKit.Internal.Cubical.SmoothPointInduction
import SquareKit.Internal.Cubical.SmoothDisplayCode

/-! Classify the constant and codiscrete images of the native decoder. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Points
open CategoryTheory Presheaf SmallUniverse Mixed.Decoding
universe u
variable {Ξ : Context.{u+1}} (a : Ξ ⟶ smallFamilyCodes.{u})

theorem native_bound : PointBound.{u+1, u} (projection (liftedDecode a)) := by
  intro I x
  let P := decodePresentation a
  let y := Ξ.elementsMk I x
  let e := ((fiberIso (liftedDecode a)).symm.app y).toEquiv
  apply small_of_injective (f := fun z => (P.equiv y).symm (e z))
  intro z w h
  exact e.injective ((P.equiv y).symm.injective h)

def nativeStages := StageFilling.constant (projection (liftedDecode a))
  ((NativeDecode.filling a).transport (fiberIso _))
  ((NativeDecode.filling a).transport_lawful _ (NativeDecode.filling_lawful a))

def constantCode := classifyFilled (PointBound.constant (native_bound a)) (nativeStages a).compose_lawful
def codiscreteCode := classifyLocal (PointBound.codiscrete (native_bound a))
  (operations (nativeStages a).compose_lawful)

end SquareKit.Cubical.SmoothModes.Points
