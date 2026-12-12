import SquareKit.Internal.Cubical.SmoothPointInduction
import SquareKit.Internal.Cubical.SmoothPullbackComposition
import SquareKit.Internal.Cubical.SmoothBackwards
import SquareKit.Internal.Cubical.SmoothChainPrefix
import SquareKit.Internal.Cubical.SmoothDependentPatch
import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothPointExtension

/-! Strict leaf computation across universes, empty patch recovery and a
retraction on the selected non-discrete cubical group nerve. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.SmoothTreeEvaluation
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite IndexedTree SmoothIndexedTree
universe u

theorem larger_leaf {A W : Ordinary.{u}} {M : Ordinary.{u+1}} {π : A ⟶ W}
    {D : Projection M W} (B : Algebra π D) {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (a : Value A X I) :
    B.fold (((includeLeaf π).app X).app I a) = B.leaf a := rfl

theorem empty_parameter (b : Bool) :
    ((treeAlgebra (𝟙 flags)).fold (emptyPatch b)).base = b := by
  rw [fold_treeAlgebra]
  rfl

open SmoothPointPatch (nerve)

def recoverNerve (g : CartesianHigherSeparation.Two) :
    Points.V (Presheaf.terminalSub nerve) ⟶ nerve :=
  Points.retract (constantNerve g).compose (constantNerve g).compose_lawful

theorem nerve_recovery (g : CartesianHigherSeparation.Two) :
    Points.j (Presheaf.terminalSub nerve) ≫ recoverNerve g = 𝟙 nerve :=
  Points.j_retract _ (constantNerve g).compose_lawful

def fromOne : EndBox (baseMap (𝟙 SmoothIndexedTree.segment)) moving (dimension.wall false) where
  cap := moving.atEnd true ≫ includeLeaf (𝟙 SmoothIndexedTree.segment)
  start := rfl
  tube := leafBox.tube
  over := leafBox.over
  natural := leafBox.natural
  top _ _ := rfl

theorem backwards_boundary :
    let x : Value SmoothIndexedTree.segment zero one := ⟨𝟙 _⟩
    let y := move x (𝟙 zero) toZero
    let F := (follow SmoothIndexedTree.segment).onTrees (follow_lawful SmoothIndexedTree.segment)
    ¬ Face.Full ((dimension.wall false).val x) ∧
      ∃ hy : Face.Full ((dimension.wall false).val y),
        move (W := trees (𝟙 SmoothIndexedTree.segment))
          ((F.backwards fromOne).val x (Cube.endpoint _ false)) (𝟙 zero) toZero =
            fromOne.tube y hy (Cube.endpoint _ false) := by
  intro x y F
  refine ⟨Bool.false_ne_true, rfl, ?_⟩
  rw [Line.natural, Cube.comp_endpoint]
  exact F.backwards_tube fromOne
    (Composition.onTrees_lawful _ (follow_lawful SmoothIndexedTree.segment)) y rfl _

theorem twice_collapsed :
    let e := mapTrees_pullback collapse_square
    let hF := Composition.onTrees_lawful (follow flags) (follow_lawful flags)
    Composition.pull (Composition.pull_lawful hF e) e = Composition.pull hF (e.paste_horiz e) :=
  Composition.pull_paste _ _ _

/-- Fill again above a motive even when the original labels have no transport. -/
theorem above_finish {A W M P : Ordinary.{u}} {π : A ⟶ W} {q : M ⟶ trees π}
    {F : Composition q} (hF : F.Lawful) {p : P ⟶ W} {φ : Extent P}
    (b : Box (q ≫ baseMap π) (Line.const p) φ) :
    ((aboveOp F).fill b).atEnd true ≫ q = Homogeneous.top b.project := by
  rw [HomogeneousOp.fill_finish _ _ (aboveOp_lawful hF)]
  exact b.aboveTop_over hF

theorem dependent_identity {A W : Ordinary.{u}} (π : A ⟶ W) :
    (DependentPatch.identity π).extend (includeLeaf π) (Category.comp_id _)
      (follow_lawful (trees π)) = 𝟙 _ :=
  DependentPatch.extend_identity (follow_lawful _)

theorem at_point {A : Ordinary.{u}} {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {S : Sieve X.unop}
    (hs : S ∈ SmoothOpenSite.topology X.unop) (d : Descent A S I) (f : X ⟶ op point) :
    let hf := Descent.mem_point S hs f
    Descent.prepend d f hf (.start I) = (Descent.restrict A S f).app I d ∧
      Descent.prepend d f hf (.finish I) = Descent.unit _ ((Descent.sample A S f hf).app I d) :=
  ⟨Descent.prepend_start _ _ _, Descent.prepend_finish _ _ _⟩

/-- The chosen retraction and the homotopy relative to the original nerve
work for each of the two distinguishable choices of filler. -/
theorem nerve_relative (g : CartesianHigherSeparation.Two) :
    let G := (constantNerve g).compose
    let hG := (constantNerve g).compose_lawful
    let p := Presheaf.terminalSub nerve
    Points.j p ≫ recoverNerve g = 𝟙 nerve ∧
      (Points.recovery G hG).reindex (Points.j p) = Points.leafRefl G hG :=
  ⟨nerve_recovery g, Points.recovery_leaf _ _⟩

end Examples.SmoothTreeEvaluation
