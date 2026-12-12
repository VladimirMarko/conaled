import SquareKit.Internal.Cubical.SmoothTotalComparison
import SquareKit.Internal.Cubical.SmoothInverseChange

/-! Base change of the chosen extension, with coordinates in the same decoder. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Extension
open CategoryTheory Limits IndexedTree Decoding
universe u
variable {Y X W B A V : Ordinary.{u+1}} {q : Y ⟶ X} {p : X ⟶ W} {b : B ⟶ A} {a : A ⟶ V}
    {m : A ⟶ X} {n : B ⟶ Y} {s : V ⟶ W}
    (d : Extension (includeLeaf p) (baseMap q))
    (h : IsPullback m a p s) (k : IsPullback n b q m)

def pre : Extension (includeLeaf a) (baseMap b) where
  code := mapTrees h.w ≫ d.code
  total := mapTrees k.w ≫ d.total
  square := by
    rw [← Category.assoc, mapTrees_leaf, Category.assoc]
    exact (mapTrees_pullback k).paste_horiz d.square

def change : (d.pre h k).space ⟶ d.space :=
  d.decoded.lift (d.pre h k).front ((d.pre h k).display ≫ mapTrees h.w)
    ((d.pre h k).decoded.w.trans (Category.assoc _ _ _).symm)

theorem change_square :
    IsPullback (d.change h k) (d.pre h k).display d.display (mapTrees h.w) :=
  (d.pre h k).decoded.of_right' d.decoded

theorem unit_change :
    (d.pre h k).unit ≫ d.change h k = mapTrees k.w ≫ d.unit := by
  apply d.decoded.hom_ext
  · rw [Category.assoc, Category.assoc, change, IsPullback.lift_fst, unit, unit,
      IsPullback.lift_fst, IsPullback.lift_fst]
    rfl
  · rw [Category.assoc, (d.change_square h k).w, ← Category.assoc, (d.pre h k).unit_square.w,
      Category.assoc, mapTrees_leaf, Category.assoc (mapTrees _), d.unit_square.w,
      ← Category.assoc (mapTrees _), mapTrees_base, Category.assoc]

theorem both_change :
    (d.pre h k).both ≫ d.change h k = n ≫ d.both := by
  rw [both, Category.assoc, unit_change, ← Category.assoc, mapTrees_leaf, Category.assoc]
end SquareKit.Cubical.SmoothModes.Mixed.Extension
