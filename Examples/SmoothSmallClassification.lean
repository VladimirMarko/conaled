import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothTreeFold
import SquareKit.Internal.Cubical.SmoothSmallClassification

/-! The tree display over the local code context has small fibers. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothSmallClassification
open CategoryTheory Limits SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open Mixed IndexedTree

open Examples.SmoothIndexedTree
abbrev codeBase := presentation.functor.obj localSystem.{0}.codes
abbrev treeDisplay := baseMap (𝟙 codeBase)

theorem tree_small : SmallFibers.{1,0} treeDisplay := small_over_large_identity codeBase

abbrev treeLocal := presentLocal treeDisplay (treePatching (𝟙 codeBase)) tree_small
  (Composition.onTrees_lawful _ (follow_lawful codeBase))

theorem tree_pullback :
    let forget := forgetPatch.{0} ≫ underlying
    IsPullback (classifyLarge treeDisplay tree_small forget treeLocal.code treeLocal.recovery)
      treeDisplay (universal forget)
      ((presentation.counitIso.app codeBase).inv ≫ presentation.functor.map treeLocal.code) :=
  local_large treeDisplay tree_small (treePatching (𝟙 codeBase))
    (Composition.onTrees_lawful _ (follow_lawful codeBase))
end Examples.SmoothSmallClassification
