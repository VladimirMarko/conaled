import SquareKit.Internal.Cubical.SmoothExtendCode
import SquareKit.Internal.Cubical.SmoothWideClassification
import SquareKit.Internal.Cubical.SmoothLiftCode

/-! Extend small local families over a possibly much larger parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Wide
open CategoryTheory Limits IndexedTree Decoding
universe u v
variable {A X W : Ordinary.{max (u+1) v}} {p : A ⟶ X} {i : X ⟶ W}
    (h : SmallFibers.{max (u+1) v, u} p) (P : LocalOperations p) (I : LocalLifting i)

def terminalMap (W : Ordinary.{max u v}) : W ⟶ raise.{u, v}.obj unitContext.{u} :=
  transformation (P := W) (W := raise.obj _) (fun _ => ULift.up PUnit.unit) (fun _ _ _ => rfl)

include I h in
theorem extend :
    ∃ (B : Ordinary.{max (u+1) v}) (r : B ⟶ W) (R : LocalOperations r)
      (a : LocalCode R decoderOps.up.{u+1, v}) (l : A ⟶ B) (s : IsPullback l p r i),
      SmallFibers.{max (u+1) v, u} r ∧
      i ≫ a.code = (localFamily h P).code ∧ l ≫ a.map = (localFamily h P).map ∧
      Composition.pull R.lawful s = P.comp ∧ R.patch.pull s = P.patch := by
  obtain ⟨B, r, R, a, l, s, k⟩ := (localFamily.{u, v} h P).extend localUniverse.up I
    (terminalMap.{u+1, v} W) rfl
  exact ⟨B, r, R, a, l, s,
    SmallFibers.pull (SmallFibers.up.{u+1, u, v} (universal_small (forgetPatch ≫ underlying))) a.square, k⟩
end SquareKit.Cubical.SmoothModes.Mixed.Wide
