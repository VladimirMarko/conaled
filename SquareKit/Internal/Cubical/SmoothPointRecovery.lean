import SquareKit.Internal.Cubical.SmoothMappingRead
import SquareKit.Internal.Cubical.SmoothLeafHomotopy

/-! Map out of the localization by extending from points. Both maps
are cubical and recovery fixes the entire restriction. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mapping
open CategoryTheory Limits IndexedTree Points Presheaf StageFilling SectionSpace
universe u
variable {K : Context.{u}}

def pointMap {S T : Over (δ K)} (x : S ⟶ T) : points S ⟶ points T :=
  Over.homMk (x.left.app here) (NatTrans.congr_app (Over.w x) here)

def time (S : Over (δ K)) : total (interval (points S).left) ⟶ (points (cylinderOver S)).left where
  app _ := TypeCat.ofHom fun x => ⟨x.1, rfl, x.2.down⟩
  naturality I J k := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Box.Side.ext (move_here (P := S.left) x.1 k).symm rfl

variable {S T : Over (δ K)} (r : S ⟶ T) (e : T ⟶ S)
    (H : cylinderOver S ⟶ S)
    (l : endpoint S false ≫ H = r ≫ e) (u : endpoint S true ≫ H = 𝟙 _)
    (a : H ≫ r = SectionSpace.forget S ≫ r)

def recovery := time S ≫ (pointMap H).left

include l in
theorem recovery_zero : endpointSub _ false ≫ recovery H = (pointMap r ≫ pointMap e).left :=
  congrArg (fun m => (pointMap m).left) l

include u in
theorem recovery_one : endpointSub _ true ≫ recovery H = 𝟙 _ :=
  congrArg (fun m => (pointMap m).left) u

include a in
theorem recovery_relative : recovery H ≫ (pointMap r).left =
    projection (interval _) ≫ (pointMap r).left :=
  congrArg (fun m => time S ≫ (pointMap m).left) a

theorem recovery_over : recovery H ≫ (points S).hom =
    projection (interval _) ≫ (points S).hom :=
  congrArg (fun m => time S ≫ m.app here) (Over.w H)
end SquareKit.Cubical.SmoothModes.Mapping
