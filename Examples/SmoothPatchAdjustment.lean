import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothPatchAdjustment

/-! The comparison retains empty-cover parameters. On a proper joint
cover its endpoint is an actual patch, even on a leaf. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothPatchAdjustment
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite SmoothGeometricSite IndexedTree SmoothIndexedTree
universe u

def blank (b : Bool) : PatchInput (baseMap (𝟙 flags)) zero one :=
  ⟨⊥, SmoothOpenSite.finite_topology_le _ empty_cover, b, emptyDatum,
    fun {_} _ {_ _} _ h => False.elim h⟩

theorem blank_end (b : Bool) :
    let R := treePatching (𝟙 flags)
    atLabel ((PatchInput.adjustment R).second.atEnd true) (blank b) = blank b ∧
      (PatchInput.patched R (blank b)).val = emptyPatch b := by
  intro R
  refine ⟨(PatchInput.adjustment_end R _).trans ?_, rfl⟩
  refine PatchInput.ext rfl rfl ?_
  intro J k Y Z f hf
  exact False.elim hf

abbrev here := op (op line)

def onJoint {A W : Ordinary.{u}} {π : A ⟶ W} (t : Total π here one) :
    Covered (trees π) here one :=
  ⟨_, SmoothOpenSite.finite_topology_le _ line_cover, t⟩

theorem joint_fixed {A W : Ordinary.{u}} {π : A ⟶ W} (t : Total π here one)
    (r : Descent.Corner one) :
    let x := Covered.unit (baseMap π) (onJoint t)
    let R := treePatching π
    PatchInput.patchSplice R x r = Covered.unit (baseMap π) (onJoint
      (reassemble _ (SmoothOpenSite.finite_topology_le _ line_cover) t)) :=
  PatchInput.patchSplice_unit _ _ _

theorem joint_leaf {A W : Ordinary.{u}} (π : A ⟶ W) (a : Value A here one) :
    let t := atLabel (includeLeaf π) a
    let x := Covered.unit (baseMap π) (onJoint t)
    (PatchInput.patched (treePatching π) x).val ≠ t := by
  intro t x h
  have e := congrArg Total.tree h
  cases e

end Examples.SmoothPatchAdjustment
