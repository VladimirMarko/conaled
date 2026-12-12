import SquareKit.Internal.Cubical.SmoothVerticalPath
import SquareKit.Internal.Cubical.SmoothRaiseComposition

/-! The fresh cube body and both endpoints survive a change of level. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Vertical
open CategoryTheory Limits IndexedTree SmoothPresentationSite Opposite
universe u v
variable {M W : Ordinary.{u}} (p : M ⟶ W) (a : Bool → (W ⟶ M))
    {X : Siteᵒᵖ} {I : Cubeᵒᵖ}

abbrev raisedEnds := fun i => raise.{u, v}.map (a i)

def Path.up (z : Path p a X I) : Path (raise.{u, v}.map p) (raisedEnds a) X I where
  base := ULift.up z.base
  body := ULift.up z.body
  over := congrArg ULift.up z.over
  boundary i := congrArg ULift.up (z.boundary i)

def Path.down (z : Path (raise.{u, v}.map p) (raisedEnds a) X I) : Path p a X I where
  base := z.base.down
  body := z.body.down
  over := congrArg ULift.down z.over
  boundary i := congrArg ULift.down (z.boundary i)

def pathIso : raise.{u, v}.obj (paths p a) ≅ paths (raise.map p) (raisedEnds a) where
  hom := transformation (fun z => Path.up p a z.down) (fun _ _ _ => rfl)
  inv := transformation (fun z => ULift.up (Path.down p a z)) (fun _ _ _ => rfl)
  hom_inv_id := by rfl
  inv_hom_id := by rfl

theorem raised_square : IsPullback (pathIso.{u, v} p a).hom (raise.map (proj p a))
    (proj (raise.map p) (raisedEnds a)) (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
end SquareKit.Cubical.SmoothModes.Vertical
