import Examples.SmoothRaisedExtension
import SquareKit.Internal.Cubical.SmoothVerticalExtension

/-! Compare the extended decoration with the direct leaf section
by a path fixed on the raised leaves. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothVerticalExtension
open CategoryTheory SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open IndexedTree SmoothRaisedExtension SmoothIndexedTree
universe u
variable {A W : Ordinary.{u}} (π : A ⟶ W)

def ends (b : Bool) : raisedTrees π ⟶ trees (labels π) :=
  if b then includeLeaf (labels π) else decorate π

theorem ends_section (b : Bool) :
    ends π b ≫ baseMap (labels π) = 𝟙 _ := by
  cases b
  · exact decorate_base π
  · exact leaf_over (labels π)

theorem decorate_relative :
    ∃ K : Line (raisedTrees π) (trees (labels π)),
      K.Above (baseMap (labels π)) (Line.const (𝟙 _)) ∧
      K.atEnd false = decorate π ∧ K.atEnd true = includeLeaf (labels π) ∧
      K.reindex (leaves π) = Line.const (leaves π ≫ includeLeaf (labels π)) := by
  have h : (Line.const (leaves π ≫ includeLeaf (labels π))).Above
      (baseMap (labels π)) (Line.const (leaves π)) := fun _ _ => rfl
  obtain ⟨K,hK,e,d⟩ := extend_line_raised (treePatching (labels π))
    (Composition.onTrees_lawful _ (follow_lawful (raisedTrees π))) (ends_section π)
    _ h (fun b => by cases b <;> rfl)
  exact ⟨K,hK,e false,e true,d⟩

end Examples.SmoothVerticalExtension
