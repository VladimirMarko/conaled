import SquareKit.Internal.Cubical.SmoothMixedDecoding
import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothTreeFold

/-! Classify a patched tree projection and recover both operations
from its split presentation. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothMixedCodes
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open Mixed IndexedTree SmoothIndexedTree RepresentableClassification

abbrev family := baseMap (𝟙 flags)
abbrev data := ofLocal family (treePatching _) (Composition.onTrees_lawful _ (follow_lawful flags))
abbrev forget := forgetPatch.{0} ≫ underlying
abbrev treeCode := raise.{0,1}.map (presentation.counitIso.app flags).inv ≫
  presentation.functor.map (localSystem.code data)
abbrev encode := raise.{0,1}.map (totalIso family).inv ≫
  presentation.functor.map (classify forget data)

theorem decoding_square : IsPullback encode (raise.map family) (universal forget) treeCode :=
  local_pullback family (treePatching _) (Composition.onTrees_lawful _ (follow_lawful flags))

theorem empty_base (b : Bool) :
    atLabel (universal forget) (atLabel encode (X := zero) (I := one) ⟨emptyPatch b⟩) =
      atLabel treeCode (X := zero) (I := one) ⟨b⟩ :=
  congrArg (fun t : raise.{0,1}.obj (trees (𝟙 flags)) ⟶ presentation.functor.obj localSystem.{0}.codes =>
    atLabel t (X := zero) (I := one) ⟨emptyPatch b⟩) decoding_square.w

theorem recover_tree_patch :
    data.patch.pull (inverse_square family) = treePatching (𝟙 flags) :=
  recover_patch family _ (Composition.onTrees_lawful _ (follow_lawful flags))

theorem recover_tree_composition :
    Composition.pull data.lawful (inverse_square family) =
      (follow flags).onTrees (follow_lawful flags) :=
  recover_comp family (Composition.onTrees_lawful _ (follow_lawful flags))

theorem substitute_twice {Γ Δ : Base.{0}} (σ : Γ ⟶ flat.obj flags) (τ : Δ ⟶ Γ) :
    localSystem.code ((data.reindex σ).reindex τ) =
      raisedSub τ ≫ raisedSub σ ≫ localSystem.code data :=
  localSystem.code_reindex_comp data σ τ
end Examples.SmoothMixedCodes
