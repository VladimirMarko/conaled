import SquareKit.Internal.Cubical.SmoothDecoderEquiv
import Examples.SmoothSmallClassification
import Examples.SmoothMixedCodes

/-! Recover both tree operations over a large code context and evaluate
the recovered inverse at the empty stage of the raised flag family. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothDecoder
open CategoryTheory Limits SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open Mixed IndexedTree Decoding
open SmoothIndexedTree SmoothSmallClassification

theorem recover_tree_composition :
    Composition.pull local_lawful tree_pullback =
      (follow codeBase).onTrees (follow_lawful codeBase) :=
  recover_local_large treeDisplay tree_small (Composition.onTrees_lawful _ (follow_lawful codeBase))
    (treePatching _)

theorem recover_tree_patch : localPatch.pull tree_pullback = treePatching (𝟙 codeBase) :=
  recover_patch_large treeDisplay tree_small (Composition.onTrees_lawful _ (follow_lawful codeBase))
    (treePatching _)

open SmoothMixedCodes

theorem empty_inverse (b : Bool) (r : Chain.Weight one) :
    ((localPatch.pull decoding_square).inverse (X := zero) (I := one) ⊥
      (SmoothOpenSite.finite_topology_le _ SmoothGeometricSite.empty_cover) ⟨emptyPatch b⟩ r).down =
    (treePatching (𝟙 flags)).inverse (X := zero) (I := one) ⊥
      (SmoothOpenSite.finite_topology_le _ SmoothGeometricSite.empty_cover) (emptyPatch b) r := by
  have h : localPatch.pull decoding_square = Patching.up.{0,1} (treePatching (𝟙 flags)) :=
    recover_patch_small family (Composition.onTrees_lawful _ (follow_lawful flags)) (treePatching _)
  rw [h]
  rfl


theorem tree_roundtrip : allLocal.view (localSystem.code data) = data :=
  local_view data

theorem reencode {Γ : Base.{0}}
    (s : RepresentableClassification.raisedContext Γ ⟶ flat.obj codeBase) :
    let c := s ≫ treeLocal.code
    localSystem.code (allLocal.view c) = c := (localEquiv Γ).apply_symm_apply _

end Examples.SmoothDecoder
