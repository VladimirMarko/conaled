import SquareKit.Internal.Cubical.SmoothExtensionComparison

/-! Both operations on the substituted display are the restrictions of the chosen ones. -/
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

theorem change_comp :
    Composition.pull d.filled (d.change_square h k) =
      Composition.pull local_lawful (d.pre h k).decoded := by
  refine (Composition.pull_paste local_lawful d.decoded (d.change_square h k)).trans ?_
  exact comp_pull_eq _ _ local_lawful (d.decoded.lift_fst _ _ _) rfl

theorem change_patch :
    d.patch.pull (d.change_square h k) = (d.pre h k).patch := by
  unfold patch
  rw [Patching.pull_paste]
  exact patch_pull_eq _ _ localPatch (d.decoded.lift_fst _ _ _) rfl

theorem unit_comp :
    Composition.pull (d.pre h k).filled (d.pre h k).unit_square =
      Composition.pull (Composition.pull_lawful d.filled d.unit_square) (mapTrees_pullback k) := by
  rw [recover_comp]
  refine Eq.trans ?_ ((Composition.pull_paste local_lawful d.square (mapTrees_pullback k)).symm.trans ?_)
  · exact comp_pull_eq _ _ _ rfl (by simp only [pre, ← Category.assoc, mapTrees_leaf])
  congr 1
  exact d.recover_comp.symm

theorem unit_patch :
    (d.pre h k).patch.pull (d.pre h k).unit_square =
      (d.patch.pull d.unit_square).pull (mapTrees_pullback k) := by
  rw [recover_patch, d.recover_patch, Patching.pull_paste]
  exact patch_pull_eq _ _ _ rfl (by simp only [pre, ← Category.assoc, mapTrees_leaf])
end SquareKit.Cubical.SmoothModes.Mixed.Extension
