import SquareKit.Internal.Cubical.GlueFilling
import SquareKit.Internal.Cubical.SmoothFreshCoordinate
import SquareKit.Internal.Cubical.SmoothExtentPart

/-! A face on which a mixed line stays inside a specified extent. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {P Q W : Ordinary.{u}}

namespace Line
variable (L : Line P W) (θ : Extent W)

def throughout : Extent P where
  val x := Face.allFresh (θ.val (L.freshAt x))
  natural x f k := by
    rw [← Face.allFresh_substitute, ← freshAt_move]
    exact congrArg Face.allFresh (θ.natural (L.freshAt x) f (Cube.extensionMap k.unop).op)

theorem throughout_full (x : Value P X I) (h : Face.Full ((L.throughout θ).val x))
    (r : Chain.Weight I) : Face.Full (θ.val (L.val x r)) := by
  rw [← freshAt_specialize, ← θ.natural]
  exact Face.full_substitute _ _ ((Face.allFresh_full _).mp h)

theorem throughout_pre (σ : Q ⟶ P) :
    (L.reindex σ).throughout θ = (L.throughout θ).reindex σ := by
  unfold throughout Extent.reindex
  congr 1
  funext X I x
  unfold freshAt reindex
  dsimp only
  rw [label_move]

def inside : Line (L.throughout θ).part θ.part where
  val x r := ⟨L.val x.val r, L.throughout_full θ x.val x.property r⟩
  natural x r f k := by
    erw [θ.part_move, (L.throughout θ).part_move]
    exact Subtype.ext (L.natural x.val r f k)

end Line
end SquareKit.Cubical.SmoothModes
