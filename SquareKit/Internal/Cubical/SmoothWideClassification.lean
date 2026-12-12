import SquareKit.Internal.Cubical.SmoothWideMaps
import SquareKit.Internal.Cubical.SmoothRaiseRecovery
import SquareKit.Internal.Cubical.SmoothWideComparison

/-! Classify u-small fibers over arbitrary larger contexts by the raised
level-u decoder, retaining both composition and patching. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Wide
open CategoryTheory IndexedTree Decoding
universe u v
variable {A W : Ordinary.{max (u+1) v}} {p : A ⟶ W} (hp : SmallFibers.{max (u+1) v, u} p)

def filled {F : Composition p} (hF : F.Lawful) :
    DisplayCode F (Composition.up_lawful.{u+1, v} composition_lawful.{u}) :=
  (filledSquares.{u, v} hp hF).displayCode hF _ (fun s =>
    compare hp s (raised_pullback underlying (view hp s hF))
      (decoded.{u, v} underlying (view hp s hF)) hF composition_lawful (recover (view hp s hF)))

def localFamily (L : LocalOperations p) :
    LocalCode L decoderOps.up.{u+1, v} :=
  (localSquares.{u, v} hp L).localCode L _ (fun s =>
    compare hp s (raised_pullback (forgetPatch ≫ underlying) (localView hp s L))
      (decoded.{u, v} (forgetPatch ≫ underlying) (localView hp s L)) L.lawful local_lawful
      (local_recover (localView hp s L))) (fun s =>
    compare_local hp s (raised_pullback (forgetPatch ≫ underlying) (localView hp s L))
      (decoded.{u, v} (forgetPatch ≫ underlying) (localView hp s L)) L.patch localPatch
      (local_patch_recover (localView hp s L)))
end SquareKit.Cubical.SmoothModes.Mixed.Wide
