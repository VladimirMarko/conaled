import SquareKit.Internal.Cubical.SmoothFlat
import SquareKit.Internal.Cubical.SmoothVerticalPath

/-! Taking points and then making them constant commutes with vertical paths. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points Opposite SmoothPresentationSite Vertical
universe u
variable {A W : Ordinary.{u}} (p : A ⟶ W) (a : Bool → (W ⟶ A))
    {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}

abbrev ends := fun i => raw.map (a i)

set_option backward.isDefEq.respectTransparency false
def toPath (z : Path p a here I) : Path (raw.map p) (ends a) X I where
  base := z.base
  body := z.body
  over := z.over.trans (move_here _ _)
  boundary i := (move_here z.body _).symm.trans (z.boundary i)

def fromPath (z : Path (raw.map p) (ends a) X I) : Path p a here I where
  base := z.base
  body := z.body
  over := z.over.trans (move_here _ _).symm
  boundary i := (move_here _ _).trans (z.boundary i)

theorem toPath_move (z : Value (raw.obj (paths p a)) X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := paths (raw.map p) (ends a)) (toPath p a (X := X) z) f k =
      toPath p a (X := Y) (move z f k) := by
  have t : move z f k = Path.act (q := p) (a := a) (X := here) z (𝟙 here) k :=
    (move_here (P := paths p a) z k).symm.trans (Path.move_eq z (𝟙 here) k)
  rw [Path.move_eq, t]
  apply Vertical.Path.ext
  · exact (move_here _ _).symm
  · exact (move_here _ _).symm

def pathIso : raw.obj (paths p a) ≅ paths (raw.map p) (ends a) where
  hom := transformation (fun z => toPath p a z) (toPath_move p a)
  inv := transformation (fun z => fromPath p a z) (by
    intro X Y I J z f k
    exact congrArg (fromPath p a) (toPath_move p a (X := X) (fromPath p a z) f k).symm)
  hom_inv_id := by rfl
  inv_hom_id := by rfl

theorem path_eval :
    Vertical.eval (pathIso p a).hom = onLine (Vertical.eval (𝟙 (paths p a))) := by
  apply Line.ext
  intro X I z j
  exact (move_here (P := A) (show Vertical.Path p a here I from z).body (Presheaf.specializeOpp I j)).symm

theorem path_square : IsPullback (pathIso p a).hom (raw.map (proj p a))
    (proj (raw.map p) (ends a)) (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
end SquareKit.Cubical.SmoothModes.Flat
