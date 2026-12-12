import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothRaisedExtension

/-! Elimination into a motive one Lean level above the labels. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothRaisedExtension
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite SmoothGeometricSite IndexedTree SmoothIndexedTree
universe u
variable {A W : Ordinary.{u}} (π : A ⟶ W)

abbrev raisedTrees := raise.{u,u+1}.obj (trees π)
abbrev leaves := raise.{u,u+1}.map (includeLeaf π)
abbrev labels := 𝟙 (raisedTrees π)

def decorate : raisedTrees π ⟶ trees (labels π) :=
  extendRaised (treePatching (labels π))
    (Composition.onTrees_lawful _ (follow_lawful (raisedTrees π)))
    (leaves π ≫ includeLeaf (labels π)) (by rw [Category.assoc, leaf_over]; rfl)

theorem decorate_leaf :
    leaves π ≫ decorate π = leaves π ≫ includeLeaf (labels π) := rfl

theorem decorate_base : decorate π ≫ baseMap (labels π) = 𝟙 (raisedTrees π) :=
  extendRaised_section _ _ _ _

theorem empty_base (b : Bool) :
    (atLabel (decorate (𝟙 flags)) (X := zero) (I := one) ⟨emptyPatch b⟩).base.down = emptyPatch b :=
  congrArg (fun a : raisedTrees (𝟙 flags) ⟶ raisedTrees (𝟙 flags) =>
    (atLabel a (X := zero) (I := one) ⟨emptyPatch b⟩).down) (decorate_base _)

theorem joint_base (x : Total π (op (op line)) one) :
    let t := reassemble _ (SmoothOpenSite.finite_topology_le _ line_cover) x
    (atLabel (decorate π) (X := op (op line)) (I := one) ⟨t⟩).base.down = t :=
  congrArg (fun a : raisedTrees π ⟶ raisedTrees π =>
    (atLabel a (X := op (op line)) (I := one)
      ⟨reassemble _ (SmoothOpenSite.finite_topology_le _ line_cover) x⟩).down) (decorate_base π)

end Examples.SmoothRaisedExtension
