import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothLocalExtension

/-! Extend into trees indexed by trees. The original labels need
no transport, filling or patch structure. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothLocalExtension
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite SmoothGeometricSite IndexedTree SmoothIndexedTree
universe u
variable {A W : Ordinary.{u}} (π : A ⟶ W)

abbrev labels (π : A ⟶ W) := 𝟙 (trees π)

def decorate : trees π ⟶ trees (labels π) :=
  extendLocal (treePatching (labels π)) (Composition.onTrees_lawful _ (follow_lawful _))
    (includeLeaf π ≫ includeLeaf (labels π)) (by rw [Category.assoc, leaf_over]; rfl)

theorem decorate_leaf :
    includeLeaf π ≫ decorate π = includeLeaf π ≫ includeLeaf (labels π) := rfl

theorem decorate_base : decorate π ≫ baseMap (labels π) = 𝟙 (trees π) :=
  extendLocal_section _ _ _ _

theorem empty_base (b : Bool) :
    (atLabel (decorate (𝟙 flags)) (emptyPatch b)).base = emptyPatch b :=
  congrArg (fun a : trees (𝟙 flags) ⟶ trees (𝟙 flags) =>
    atLabel a (X := zero) (I := one) (emptyPatch b)) (decorate_base _)

theorem joint_base (x : Total π (op (op line)) one) :
    let t := reassemble _ (SmoothOpenSite.finite_topology_le _ line_cover) x
    (atLabel (decorate π) t).base = t :=
  congrArg (fun a : trees π ⟶ trees π =>
    atLabel a (X := op (op line)) (I := one) (reassemble _ (SmoothOpenSite.finite_topology_le _ line_cover) x))
    (decorate_base π)

end Examples.SmoothLocalExtension
