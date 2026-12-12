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

end Examples.SmoothTreeEvaluation
