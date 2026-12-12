import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothTransportFiber

/-! A nonconstant prescribed path is recovered even on a newly full face. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothTransportFiber
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite IndexedTree SmoothIndexedTree
abbrev base := SmoothIndexedTree.segment
abbrev face := dimension.wall false
abbrev F := (follow base).onTrees (follow_lawful base)
theorem lawful : F.Lawful := Composition.onTrees_lawful _ (follow_lawful base)
abbrev leaf := includeLeaf (𝟙 base)
abbrev L := Line.const (𝟙 base)
abbrev wall := face.incl ≫ leaf

def problem : SmoothModes.Transport.Problem F L face where
  a := leaf
  ha := rfl
  t := wall
  ht := rfl
  p := F.returnLine (L.reindex face.incl) wall rfl
  above := F.returnLine_over lawful (L := L.reindex face.incl) (a := wall) rfl
  start := rfl
  finish := F.returnLine_start lawful (L := L.reindex face.incl) (a := wall) rfl

theorem nonconstant : problem.p.atEnd false ≠ problem.p.atEnd true := by
  rw [problem.finish]
  have h : problem.p.atEnd false = F.comp _ _ (Composition.emptyEndBox
      (π := baseMap (𝟙 base)) (L := L.reindex face.incl) (a := wall) rfl).reverse :=
    F.backwards_finish _ lawful
  rw [h]
  intro e
  let x : Value face.part zero vertex := ⟨⟨Cube.endpoint _ false⟩, rfl⟩
  have k := congrArg (fun m : face.part ⟶ trees (𝟙 base) => (atLabel m x).tree) e
  have no_leaf {m : face.part ⟶ base}
      (b : Box (baseMap (𝟙 base)) (Line.const m) (Extent.empty face.part)) :
      (Homogeneous.result b x).tree ≠ Raw.leaf x.val := by
    have hn : ¬ Face.Full ((Extent.empty face.part).val x) := Bool.false_ne_true
    simp only [Homogeneous.result, hn, ↓reduceDIte]
    intro l; cases l
  exact no_leaf _ k

theorem preserve_path :
    (problem.path lawful).reindex face.incl = problem.p ∧
    (problem.path lawful).atEnd false ≠ (problem.path lawful).atEnd true := by
  refine ⟨problem.path_face lawful, fun h => nonconstant ?_⟩
  rw [← problem.path_face lawful]
  exact congrArg (face.incl ≫ ·) h

theorem becomes_full :
    let x : Value base zero one := ⟨𝟙 _⟩
    let y := move x (𝟙 zero) toZero
    ¬ Face.Full (face.val x) ∧
      ∃ h : Face.Full (face.val y), ∀ j,
        (problem.path lawful).val y j = problem.p.val (X := zero) (I := vertex) ⟨y, h⟩ j := by
  intro x y
  refine ⟨Bool.false_ne_true, rfl, fun j => ?_⟩
  exact congrArg (fun K : Line face.part (trees (𝟙 base)) =>
    K.val (X := zero) (I := vertex) ⟨y, rfl⟩ j) (problem.path_face lawful)

end Examples.SmoothTransportFiber
