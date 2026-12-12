import SquareKit.Internal.Cubical.SmoothModeSize
import SquareKit.Internal.Cubical.LargeFamilyFillingRecovery

/-! Evaluate a mixed display at the point and classify its chosen native filling. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Points
open CategoryTheory Presheaf SmallUniverse
universe u
variable {A W : Ordinary.{u+1}} {p : A ⟶ W} (hp : SmallFibers.{u+1, u} p)
    {F : Composition p} (hF : F.Lawful)

def presentation : SmallPresentation.Data (fiberAt p here) :=
  let _ : ∀ x, Small.{u} ((fiberAt p here).obj x) := fun x => hp (X := here) (I := x.obj) x.val
  SmallPresentation.Data.ofSmall _

abbrev code := (presentation hp).code ((F.toStages hF).op here) ((F.toStages hF).lawful here)
abbrev decoding := (presentation hp).nativeIso ((F.toStages hF).op here) ((F.toStages hF).lawful here)

theorem code_recovery :
    (NativeDecode.filling (code hp hF)).transport (decoding hp hF) = (F.toStages hF).op here :=
  (presentation hp).native_filling_recovery _ _
end SquareKit.Cubical.SmoothModes.Points
