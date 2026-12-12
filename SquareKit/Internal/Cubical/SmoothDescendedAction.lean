import SquareKit.Internal.Cubical.SmoothFlat

/-! Relabeling on the localized left image and its unit at points. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Points
open CategoryTheory Limits IndexedTree Presheaf StageFilling
universe u
variable {A B C K L M : Context.{u}} {p : A ⟶ K} {q : B ⟶ L} {r : C ⟶ M}
    {x : A ⟶ B} {y : B ⟶ C} {s : K ⟶ L} {t : L ⟶ M}
    (h : x ≫ q = p ≫ s) (k : y ≫ r = q ≫ t)

abbrev image (p : A ⟶ K) := trees (delta p)
abbrev projectionMap (p : A ⟶ K) := baseMap (delta p)

def action : image p ⟶ image q :=
  mapTrees (show delta x ≫ delta q = delta p ≫ delta s from congrArg delta h)

theorem action_over : action h ≫ projectionMap q = projectionMap p ≫ delta s := mapTrees_base _

theorem action_id (p : A ⟶ K) :
    action (show 𝟙 A ≫ p = p ≫ 𝟙 _ by simp) = 𝟙 _ := mapTrees_id _

theorem action_comp :
    action (show (x ≫ y) ≫ r = p ≫ (s ≫ t) by
      rw [Category.assoc, k, ← Category.assoc, h, Category.assoc]) = action h ≫ action k :=
  mapTrees_comp (show delta x ≫ delta q = delta p ≫ delta s from congrArg delta h)
    (show delta y ≫ delta r = delta q ≫ delta t from congrArg delta k)

theorem unit_natural : j p ≫ (action h).app here = x ≫ j q :=
  NatTrans.congr_app (mapTrees_leaf (show delta x ≫ delta q = delta p ≫ delta s from
    congrArg delta h)) here

theorem unit_over (p : A ⟶ K) : j p ≫ (projectionMap p).app here = p :=
  NatTrans.congr_app (leaf_over (delta p)) here

theorem action_square (e : IsPullback x p q s) :
    IsPullback (action e.w) (projectionMap p) (projectionMap q) (delta s) :=
  mapTrees_pullback (IsPullback.of_forall_isPullback_app fun _ => e)
end SquareKit.Cubical.SmoothModes.Points
