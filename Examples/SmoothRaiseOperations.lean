import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothTreeFold
import SquareKit.Internal.Cubical.SmoothRaiseChange

/-! Change the level of the chosen tree composition and empty-cover inverse. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothRaiseOperations
open CategoryTheory SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothIndexedTree IndexedTree
universe u

abbrev liftedPatch := Patching.up.{0,1} (treePatching (𝟙 flags))

theorem empty_inverse (b : Bool) (r : Chain.Weight one) :
    (liftedPatch.inverse (X := zero) (I := one) ⊥
      (SmoothOpenSite.finite_topology_le _ SmoothGeometricSite.empty_cover) ⟨emptyPatch b⟩ r).down =
    (treePatching (𝟙 flags)).inverse (X := zero) (I := one) ⊥
      (SmoothOpenSite.finite_topology_le _ SmoothGeometricSite.empty_cover) (emptyPatch b) r := rfl

theorem distinguish {A W : Ordinary.{u}} {π : A ⟶ W}
    {F G : Composition π} (hF : F.Lawful) (hG : G.Lawful) (h : F ≠ G) :
    Composition.up.{u,u+1} hF ≠ Composition.up hG := by
  intro e
  exact h ((Composition.up_lower hF).symm.trans
    ((congrArg Composition.lower e).trans (Composition.up_lower hG)))

theorem tree_composition :
    (Composition.up.{0,1} (Composition.onTrees_lawful _ (follow_lawful flags))).lower =
      (follow flags).onTrees (follow_lawful flags) :=
  Composition.up_lower _

end Examples.SmoothRaiseOperations
