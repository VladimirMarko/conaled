import SquareKit.Internal.Cubical.TinyInterval
import SquareKit.Internal.RightSmall

/-! Relative size of both right adjoints in the interval diagram. -/
set_option warningAsError true
set_option autoImplicit false
namespace SquareKit.Cubical.Presheaf.Tiny
open CategoryTheory
universe u v
variable {X Y : Context.{u}} {p : X ⟶ Y}
    (h : ∀ I (y : Y.obj I), Small.{v} {x // p.app I x = y})
include h

theorem shift_bound (I : Cubeᵒᵖ) (y : (shift.obj Y).obj I) :
    Small.{v} {x // (shift.map p).app I x = y} :=
  h (Cube.extension.op.obj I) y

theorem tiny_bound (I : Cubeᵒᵖ) (y : (Cube.extension.op.ran.obj Y).obj I) :
    Small.{v} {x // (Cube.extension.op.ran.map p).app I x = y} := by
  apply RepresentableClassification.right_small tiny h I
  intro J
  change Small.{v} (ULift.{u} (Cube.extend J.unop ⟶ I.unop))
  infer_instance
end SquareKit.Cubical.Presheaf.Tiny
