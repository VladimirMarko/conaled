import SquareKit.Internal.Cubical.SmoothPathComposite
import SquareKit.Internal.Cubical.SmoothSectionLine

/-! Restrict a chosen composition square, including its reversed side. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.PathComposite
open CategoryTheory Limits IndexedTree Box PathStart
universe u
variable {W M P Q R : Ordinary.{u}} {p : M ⟶ W} {w : P ⟶ W}
    {L H : Line P M} (C : PathComposite p w L H) (f : Q ⟶ P)

def reindex : PathComposite p (f ≫ w) (L.reindex f) (H.reindex f) where
  square := C.square.reindex (cylinderMap f)
  vertical t j := C.vertical (atLabel (cylinderMap f) t) j
  left := congrArg (cylinderMap f ≫ ·) C.left
  right := congrArg (cylinderMap f ≫ ·) C.right
  top := congrArg (fun K => Line.reindex K f) C.top

theorem path_reindex : (C.reindex f).path = C.path.reindex f := rfl

theorem square_paste (g : R ⟶ Q) :
    ((C.reindex f).reindex g).square = (C.reindex (g ≫ f)).square := rfl

end SquareKit.Cubical.SmoothModes.PathComposite
