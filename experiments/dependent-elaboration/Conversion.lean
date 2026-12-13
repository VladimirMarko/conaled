import SquareKit.FiniteOverlap.TwoPoint

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

/-! Move just the left triangle across an explicitly typed boundary. -/
namespace IndexedMap.TwoPoint.Probe
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram.TwoPoint
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram FiniteHigherCell
variable {F T : Diagram Open} {H K : Maps F T}

def core (a : IndexedMapping.Arrow H K) : FiniteHigherCell.ArrowCore (old H) (old K) where
  top := a.obj {false,true}
  left := a.obj {false}
  right := a.obj {true}
  empty := a.obj ∅
  topLeft := a.edge (show ({false} : Open) < {false,true} by decide)
  topRight := a.edge (show ({true} : Open) < {false,true} by decide)
  topEmpty := a.edge (show (∅ : Open) < {false,true} by decide)
  leftEmpty := a.edge (show (∅ : Open) < {false} by decide)
  rightEmpty := a.edge (show (∅ : Open) < {true} by decide)

theorem boundary (a : IndexedMapping.Arrow H K) (x : (toOld F).top) :
    (leftChi (old H) x).hom ▷ (toOld T).r0.map ((core a).top.app x) ≫
        (leftPastedSquare (core a) x).hom =
      (leftDirectSquare (core a) x).hom ≫
        (core a).empty.app (((toOld F).rL.comp (toOld F).sL).obj x) ◁ (leftChi (old K) x).hom := by
  exact a.pair (show (∅ : Open) < {false} by decide) (show ({false} : Open) < {false,true} by decide) x

def arrow (a : IndexedMapping.Arrow H K) : FiniteHigherCell.Arrow (old H) (old K) where
  toArrowCore := core a
  leftCoherence := boundary a
  rightCoherence := by
    intro x
    have w := a.pair (show (∅ : Open) < {true} by decide) (show ({true} : Open) < {false,true} by decide) x
    exact w

end IndexedMap.TwoPoint.Probe
end SquareKit.FiniteOverlap
