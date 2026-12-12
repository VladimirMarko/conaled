import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothLeafHomotopy

/-! Take a second tree family over the entire first one. Test relative
recovery after two substitutions and read the restricted homotopy. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothLeafSections
open CategoryTheory Limits SquareKit.Cubical SquareKit.Cubical.SmoothModes
open IndexedTree SectionSpace SmoothIndexedTree
universe u
variable {A W : Ordinary.{u}} (π : A ⟶ W)

abbrev family := baseMap (𝟙 (trees π))

def homotopy : cylinderOver (sectionSpace π (family π)) ⟶ sectionSpace π (family π) :=
  recoveryTrace (treePatching _) (Composition.onTrees_lawful _ (follow_lawful (trees π)))

theorem full_branch :
    (readTrace _ _ _ _ (onLeaves (homotopy π))).val =
      Box.parameter (Extent.top _) ≫ (read _ _ _ _ (restrictSections π (family π))).val := by
  rw [← restrictSections_apply, homotopy, recoveryTrace_relative, read_forget]

variable {S T : Over W}
theorem twice (g : cylinderOver T ⟶ S) (x : S ⟶ cylinderOver (sectionSpace π (family π))) :
    (readTrace _ _ _ _ (onLeaves (g ≫ x ≫ homotopy π))).val =
      (readTrace _ _ _ _ (g ≫ x ≫ SectionSpace.forget _ ≫ restrictSections π (family π))).val := by
  rw [← restrictSections_apply, Category.assoc, Category.assoc, homotopy, recoveryTrace_relative]

theorem recover (x : S ⟶ sectionSpace π (family π)) :
    x ≫ endpoint _ true ≫ homotopy π = x := by
  rw [homotopy, recoveryTrace_one, Category.comp_id]

end Examples.SmoothLeafSections
