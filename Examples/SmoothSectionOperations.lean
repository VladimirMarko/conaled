import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothSectionComposition
import SquareKit.Internal.Cubical.SmoothSectionPatch
import SquareKit.Internal.Cubical.SmoothTreeFold

/-! Use both dependent products of the restriction comparison. At the
empty cover read the patched function at its sole argument. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothSectionOperations
open CategoryTheory SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SectionSpace IndexedTree SmoothIndexedTree SmoothGeometricSite
universe u
variable {A W M : Ordinary.{u}} {π : A ⟶ W} {q : M ⟶ trees π}

theorem filled_sections {F : Composition π} {G : Composition q} (hF : F.Lawful) (hG : G.Lawful) :
    (SectionSpace.compose (includeLeaf π) hF hG).Lawful ∧
      (SectionSpace.compose (𝟙 (trees π)) (Composition.onTrees_lawful F hF) hG).Lawful :=
  ⟨compose_lawful _ _ _, compose_lawful _ _ _⟩

abbrev family := baseMap (𝟙 flags)
abbrev functions := display (𝟙 flags) (𝟙 flags) family

def empty (b : Bool) : PatchInput functions zero one where
  sieve := ⊥
  covers := SmoothOpenSite.finite_topology_le _ empty_cover
  base := b
  data := {
    get := fun {_} _ {_ _} _ h => False.elim h
    natural := fun {_ _} _ _ {_ _} _ h => False.elim h
    omit_zero := fun {_} _ {_ _ _ _} _ h => False.elim h }
  over := fun {_} _ {_ _} _ h => False.elim h

theorem empty_read (b : Bool) :
    let s := SectionSpace.patch (treePatching (𝟙 flags)) (𝟙 flags) (𝟙 flags)
    app (atLabel s.left (empty b)) b
      (congrArg (fun d => atLabel d (empty b)) (Over.w s)) = emptyPatch b := by
  intro s
  refine (patch_app (treePatching (𝟙 flags)) (empty b) b rfl _).trans ?_
  have h : (applyInput (empty b) b rfl).data = emptyDatum := by
    apply Descent.ext
    funext J k Y Z g hg
    exact False.elim hg
  have e (d : Descent (trees (𝟙 flags)) (X := zero) ⊥ one)
      (hd : PatchOver (Projection.ofMap family) (I := one) (X := zero) b d) (he : d = emptyDatum) :
      (treePatching (𝟙 flags)).patch (empty b).covers b d hd = emptyPatch b := by
    subst d
    rfl
  exact e _ (applyInput (empty b) b rfl).over h

end Examples.SmoothSectionOperations
