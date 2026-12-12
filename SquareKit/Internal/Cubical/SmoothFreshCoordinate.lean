import SquareKit.Internal.Cubical.SmoothVerticalPath

/-! Read a mixed line at a fresh cube coordinate. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
open Presheaf (dropOpp specializeOpp)
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {P W : Ordinary.{u}}

namespace Line
variable (L : Line P W)

def freshAt (x : Value P X I) : Value W X (Vertical.next I) :=
  L.val (move x (𝟙 X) (dropOpp I)) (Cube.fresh I.unop)

theorem freshAt_move (x : Value P X I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (L.freshAt x) f (Vertical.step k) = L.freshAt (move x f k) := by
  unfold freshAt
  rw [L.natural, move_move, move_move, Category.id_comp, Category.comp_id]
  rw [Vertical.drop_step]
  exact congrArg (L.val _) (Cube.extensionMap_fresh k.unop)

theorem freshAt_specialize (x : Value P X I) (r : Chain.Weight I) :
    move (L.freshAt x) (𝟙 X) (specializeOpp I r) = L.val x r := by
  unfold freshAt
  rw [L.natural, move_move, Category.id_comp, show dropOpp I ≫ specializeOpp I r = 𝟙 I from
    Quiver.Hom.unop_inj (Cube.pair_drop (Cube.identity I.unop) r), move_id]
  exact congrArg (L.val x) (Cube.pair_fresh (Cube.identity I.unop) r)

end Line
end SquareKit.Cubical.SmoothModes
