import SquareKit.FiniteOverlap.Mapping

/-! Presentation of the original two-point diagrams and their full mapping bicategory. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedDiagram.TwoPoint
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
abbrev Open := Finset Bool

def fiber (F : FullDiagram.{0,0,0}) (U : Open) : Type :=
  if U = ∅ then F.empty else if U = {false} then F.left else if U = {true} then F.right else F.top
instance (F : FullDiagram.{0,0,0}) (U : Open) : Bicategory.{0,0} (fiber F U) := by
  unfold fiber
  split <;> (try infer_instance)
  split <;> (try infer_instance)
  split <;> infer_instance

private theorem open_cases (U : Open) :
    U = ∅ ∨ U = {false} ∨ U = {true} ∨ U = {false,true} := by
  revert U
  decide

def casesOpen {P : Open → Sort*} (U : Open)
    (empty : P ∅) (left : P {false}) (right : P {true}) (top : P {false,true}) : P U := by
  by_cases h : U = ∅
  · subst U; exact empty
  by_cases hL : U = {false}
  · subst U; exact left
  by_cases hR : U = {true}
  · subst U; exact right
  have hT : U = {false,true} := (open_cases U).resolve_left h |>.resolve_left hL |>.resolve_left hR
  subst U
  exact top

def restriction (F : FullDiagram.{0,0,0}) {U V : Open} (h : U < V) :
    Pseudofunctor (fiber F V) (fiber F U) := by
  revert h
  induction U using casesOpen <;> induction V using casesOpen
  all_goals intro h; try (exfalso; revert h; decide)
  all_goals first | exact F.sL | exact F.sR | exact F.rL | exact F.rR | exact F.r0

def comparison (F : FullDiagram.{0,0,0}) {U V W : Open} (hUV : U < V) (hVW : V < W) :
    Bicategory.Equivalence ((restriction F hVW).comp (restriction F hUV))
      (restriction F (lt_trans hUV hVW)) := by
  revert hUV hVW
  induction U using casesOpen <;> induction V using casesOpen <;>
    induction W using casesOpen
  all_goals intro hUV hVW; try (exfalso; revert hUV hVW; decide)
  all_goals first | exact F.cL | exact F.cR

theorem no_triple {U V W X : Open} (hUV : U < V) (hVW : V < W) (hWX : W < X) : False := by
  have h : ¬ ∃ U V W X : Open, U < V ∧ V < W ∧ W < X := by decide
  exact h ⟨U, V, W, X, hUV, hVW, hWX⟩

def ofOld (F : FullDiagram.{0,0,0}) : Diagram Open where
  fiber := fiber F
  restriction := restriction F
  comparison := comparison F
  associativity hUV hVW hWX := False.elim (no_triple hUV hVW hWX)
  pentagon hUV hVW hWX _ := False.elim (no_triple hUV hVW hWX)

def toOld (F : Diagram Open) : FullDiagram.{0,0,0} where
  top := F.fiber {false,true}
  left := F.fiber {false}
  right := F.fiber {true}
  empty := F.fiber ∅
  rL := F.restriction (show ({false} : Open) < {false,true} by decide)
  rR := F.restriction (show ({true} : Open) < {false,true} by decide)
  r0 := F.restriction (show (∅ : Open) < {false,true} by decide)
  sL := F.restriction (show (∅ : Open) < {false} by decide)
  sR := F.restriction (show (∅ : Open) < {true} by decide)
  cL := F.comparison (show (∅ : Open) < {false} by decide)
    (show ({false} : Open) < {false,true} by decide)
  cR := F.comparison (show (∅ : Open) < {true} by decide)
    (show ({true} : Open) < {false,true} by decide)

theorem old_recovery (F : FullDiagram.{0,0,0}) : toOld (ofOld F) = F := by
  cases F
  rfl
end IndexedDiagram.TwoPoint
namespace IndexedMap
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open scoped Pseudofunctor.StrongTrans
namespace TwoPoint
open IndexedDiagram.TwoPoint
variable {F T : FullDiagram.{0,0,0}}

def obj (H : FiniteHigherMap.Map (F := F) (T := T)) (U : Open) :
    Pseudofunctor ((ofOld F).fiber U) ((ofOld T).fiber U) := by
  induction U using casesOpen
  · exact H.empty
  · exact H.left
  · exact H.right
  · exact H.top

def edge (H : FiniteHigherMap.Map (F := F) (T := T)) {U V : Open} (h : U < V) :
    Bicategory.Equivalence (((ofOld F).restriction h).comp (obj H U))
      ((obj H V).comp ((ofOld T).restriction h)) := by
  revert h
  induction U using casesOpen <;> induction V using casesOpen
  all_goals intro h; try (exfalso; revert h; decide)
  all_goals first | exact H.topLeft | exact H.topRight | exact H.topEmpty | exact H.leftEmpty | exact H.rightEmpty

def raw (H : FiniteHigherMap.Map (F := F) (T := T)) : RawMap (ofOld F).toCore (ofOld T).toCore where
  obj := obj H
  edge := edge H

def pairData (H : FiniteHigherMap.Map (F := F) (T := T)) :
    PairData (ofOld F).toCore (ofOld T).toCore where
  toRawMap := raw H
  pair {U V W} hUV hVW := by
    revert hUV hVW
    induction U using casesOpen <;> induction V using casesOpen <;> induction W using casesOpen
    all_goals intro hUV hVW; try (exfalso; revert hUV hVW; decide)
    all_goals first | exact H.leftCoherence | exact H.rightCoherence

def recover (H : PairData (ofOld F).toCore (ofOld T).toCore) :
    FiniteHigherMap.Map (F := F) (T := T) where
  top := H.obj {false,true}
  left := H.obj {false}
  right := H.obj {true}
  empty := H.obj ∅
  topLeft := H.edge (show ({false} : Open) < {false,true} by decide)
  topRight := H.edge (show ({true} : Open) < {false,true} by decide)
  topEmpty := H.edge (show (∅ : Open) < {false,true} by decide)
  leftEmpty := H.edge (show (∅ : Open) < {false} by decide)
  rightEmpty := H.edge (show (∅ : Open) < {true} by decide)
  leftCoherence := H.pair (show (∅ : Open) < {false} by decide)
    (show ({false} : Open) < {false,true} by decide)
  rightCoherence := H.pair (show (∅ : Open) < {true} by decide)
    (show ({true} : Open) < {false,true} by decide)

theorem old_map_recovery (H : FiniteHigherMap.Map (F := F) (T := T)) : recover (pairData H) = H := by
  cases H
  rfl
end TwoPoint
end IndexedMap
namespace IndexedMapTriple
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
namespace TwoPoint
open IndexedDiagram.TwoPoint
variable {F T : FullDiagram.{0,0,0}}
def ofOldMap (H : FiniteHigherMap.Map (F := F) (T := T)) : Map (ofOld F) (ofOld T) where
  toPairData := IndexedMap.TwoPoint.pairData H
  triple hij hjk hkl _ := False.elim (no_triple hij hjk hkl)

theorem old_map_recovery (H : FiniteHigherMap.Map (F := F) (T := T)) :
    IndexedMap.TwoPoint.recover (ofOldMap H).toPairData = H :=
  IndexedMap.TwoPoint.old_map_recovery H
end TwoPoint
end IndexedMapTriple

namespace IndexedMap.TwoPoint
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram.TwoPoint
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram
variable {F T : Diagram Open}
abbrev Maps (F T : Diagram Open) := IndexedMapTriple.Map F T
def old (H : Maps F T) : FiniteHigherMap.Map (F := toOld F) (T := toOld T) where
  top := H.obj {false,true}
  left := H.obj {false}
  right := H.obj {true}
  empty := H.obj ∅
  topLeft := H.edge (show ({false} : Open) < {false,true} by decide)
  topRight := H.edge (show ({true} : Open) < {false,true} by decide)
  topEmpty := H.edge (show (∅ : Open) < {false,true} by decide)
  leftEmpty := H.edge (show (∅ : Open) < {false} by decide)
  rightEmpty := H.edge (show (∅ : Open) < {true} by decide)
  leftCoherence := H.pair (show (∅ : Open) < {false} by decide)
    (show ({false} : Open) < {false,true} by decide)
  rightCoherence := H.pair (show (∅ : Open) < {true} by decide)
    (show ({true} : Open) < {false,true} by decide)

variable {H K : Maps F T}
def arrow (a : IndexedMapping.Arrow H K) : FiniteHigherCell.Arrow (old H) (old K) where
  top := a.obj {false,true}
  left := a.obj {false}
  right := a.obj {true}
  empty := a.obj ∅
  topLeft := a.edge (show ({false} : Open) < {false,true} by decide)
  topRight := a.edge (show ({true} : Open) < {false,true} by decide)
  topEmpty := a.edge (show (∅ : Open) < {false,true} by decide)
  leftEmpty := a.edge (show (∅ : Open) < {false} by decide)
  rightEmpty := a.edge (show (∅ : Open) < {true} by decide)
  leftCoherence := by
    intro x
    have w := a.pair (show (∅ : Open) < {false} by decide) (show ({false} : Open) < {false,true} by decide) x
    dsimp only [FiniteHigherCell.leftChi, FiniteHigherCell.leftPastedSquare,
      FiniteHigherCell.leftDirectSquare,
      FiniteHigherCell.rightChi, FiniteHigherCell.leftPastedAppIso, FiniteHigherCell.rightPastedAppIso,
      old, toOld, IndexedMapTriple.triangleMap, IndexedMap.triangleDiagram,
      RawMap.triangle, IndexedMapping.ArrowCore.triangle] at w ⊢
    exact w
  rightCoherence := by
    intro x
    have w := a.pair (show (∅ : Open) < {true} by decide) (show ({true} : Open) < {false,true} by decide) x
    dsimp only [FiniteHigherCell.leftChi, FiniteHigherCell.rightPastedSquare,
      FiniteHigherCell.rightDirectSquare, FiniteHigherCell.leftDirectSquare, FiniteHigherCell.leftPastedSquare,
      FiniteHigherCell.rightChi, FiniteHigherCell.leftPastedAppIso, FiniteHigherCell.rightPastedAppIso,
      old, toOld, IndexedMapTriple.triangleMap, IndexedMap.triangleDiagram,
      RawMap.triangle, IndexedMapping.ArrowCore.triangle] at w ⊢
    exact w

end IndexedMap.TwoPoint

namespace IndexedMap.TwoPoint
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram.TwoPoint
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram
variable {F T : Diagram Open}
variable {H K : Maps F T}

def cell {a b : IndexedMapping.Arrow H K} (m : IndexedMapping.Cell a b) :
    FiniteHigherCell.Cell (arrow a) (arrow b) where
  top := m.obj {false,true}
  left := m.obj {false}
  right := m.obj {true}
  empty := m.obj ∅
  topLeft := m.edge (show ({false} : Open) < {false,true} by decide)
  topRight := m.edge (show ({true} : Open) < {false,true} by decide)
  topEmpty := m.edge (show (∅ : Open) < {false,true} by decide)
  leftEmpty := m.edge (show (∅ : Open) < {false} by decide)
  rightEmpty := m.edge (show (∅ : Open) < {true} by decide)

def forget (F T : Diagram Open) :
    Pseudofunctor (Maps F T) (FiniteHigherMap.Map (F := toOld F) (T := toOld T)) where
  obj := old
  map := arrow
  map₂ := cell
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left := by
    intro a b c f g h η
    apply FiniteHigherCell.Cell.ext
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false,true}).map₂_whisker_left f η
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false}).map₂_whisker_left f η
    · exact (IndexedMapping.evaluate (F := F) (T := T) {true}).map₂_whisker_left f η
    · exact (IndexedMapping.evaluate (F := F) (T := T) ∅).map₂_whisker_left f η
  map₂_whisker_right := by
    intro a b c f g η h
    apply FiniteHigherCell.Cell.ext
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false,true}).map₂_whisker_right η h
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false}).map₂_whisker_right η h
    · exact (IndexedMapping.evaluate (F := F) (T := T) {true}).map₂_whisker_right η h
    · exact (IndexedMapping.evaluate (F := F) (T := T) ∅).map₂_whisker_right η h
  map₂_associator := by
    intro a b c d f g h
    apply FiniteHigherCell.Cell.ext
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false,true}).map₂_associator f g h
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false}).map₂_associator f g h
    · exact (IndexedMapping.evaluate (F := F) (T := T) {true}).map₂_associator f g h
    · exact (IndexedMapping.evaluate (F := F) (T := T) ∅).map₂_associator f g h
  map₂_left_unitor := by
    intro a b f
    apply FiniteHigherCell.Cell.ext
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false,true}).map₂_left_unitor f
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false}).map₂_left_unitor f
    · exact (IndexedMapping.evaluate (F := F) (T := T) {true}).map₂_left_unitor f
    · exact (IndexedMapping.evaluate (F := F) (T := T) ∅).map₂_left_unitor f
  map₂_right_unitor := by
    intro a b f
    apply FiniteHigherCell.Cell.ext
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false,true}).map₂_right_unitor f
    · exact (IndexedMapping.evaluate (F := F) (T := T) {false}).map₂_right_unitor f
    · exact (IndexedMapping.evaluate (F := F) (T := T) {true}).map₂_right_unitor f
    · exact (IndexedMapping.evaluate (F := F) (T := T) ∅).map₂_right_unitor f
end IndexedMap.TwoPoint

end SquareKit.FiniteOverlap
