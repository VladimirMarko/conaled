import SquareKit.Internal.Cubical.SmoothWideNames
import SquareKit.Internal.Cubical.SmoothRaiseAssembly

/-! Compatible code and total maps for each of the filled and local decoders. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Wide
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree SplitPresheaf
open RepresentableClassification
universe u v
variable {P Q : Ordinary.{u}} {A W : Ordinary.{max (u+1) v}}
    {p : A ⟶ W} (hp : SmallFibers.{max (u+1) v, u} p)
    (s : raise.{u, max (u+1) v}.obj P ⟶ W) (t : Q ⟶ P)

open Decoding

def filledSquares {F : Composition p} (hF : F.Lawful) :
    ProbeSquares.{u, max (u+1) v} p (raise.{u+1, v}.map decoderMap) where
  code := {
    app := fun s => name.{u, v} (S := filledSystem) (view hp s hF)
    pre := by
      intro P Q s t
      rw [← view_pre hp s t hF]
      exact name_pre t (S := filledSystem) (view hp s hF) }
  total := total hp
  proj := proj hp
  left := front hp
  input := square hp
  right := fun s => label.{u, v} underlying (view hp s hF)
  output := fun s => decoded.{u, v} underlying (view hp s hF)
  restrict := by
    intro P Q s t
    refine ⟨raise.map (along hp s t), front_pre hp s t, ?_, ?_⟩
    · have r := label_pre.{u, v} t underlying (view hp s hF) (lift (family hp s) (flat.map t))
        (fun _ _ => rfl) (fun _ _ => HEq.rfl)
      exact r.trans (eq_of_heq (show HEq (label.{u, v} underlying ((view hp s hF).reindex (flat.map t)))
          (label.{u, v} underlying (view hp (raise.map t ≫ s) hF)) by rw [view_pre]))
    · rfl

def localSquares (L : LocalOperations p) :
    ProbeSquares.{u, max (u+1) v} p (raise.{u+1, v}.map localMap) where
  code := {
    app := fun s => name.{u, v} (S := localSystem) (localView hp s L)
    pre := by
      intro P Q s t
      rw [← localView_pre hp s t L]
      exact name_pre t (S := localSystem) (localView hp s L) }
  total := total hp
  proj := proj hp
  left := front hp
  input := square hp
  right := fun s => label.{u, v} (forgetPatch ≫ underlying) (localView hp s L)
  output := fun s => decoded.{u, v} (forgetPatch ≫ underlying) (localView hp s L)
  restrict := by
    intro P Q s t
    refine ⟨raise.map (along hp s t), front_pre hp s t, ?_, ?_⟩
    · have r := label_pre.{u, v} t (forgetPatch ≫ underlying) (localView hp s L)
        (lift (family hp s) (flat.map t))
        (fun _ _ => rfl) (fun _ _ => HEq.rfl)
      exact r.trans (eq_of_heq (show HEq (label.{u, v} (forgetPatch ≫ underlying)
          ((localView hp s L).reindex (flat.map t))) (label.{u, v} (forgetPatch ≫ underlying)
            (localView hp (raise.map t ≫ s) L)) by rw [localView_pre]))
    · rfl
end SquareKit.Cubical.SmoothModes.Mixed.Wide
