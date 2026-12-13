import Examples.SmoothUnivalence
import SquareKit.Internal.Cubical.SmoothLocalPatch
import Examples.SmoothCodePath
import Examples.SmoothIndexedTree

/-! The inverse at the empty and joint covers, and recovery of the
classified tree operations at the generic parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothLocalPatch
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite SmoothGeometricSite IndexedTree Mixed Decoding PatchCode
open SmoothIndexedTree
universe u

theorem recover_patch : localPatch.pull patch_square.{u} = treePatching inputs :=
  recover_patch_large reflected reflected_small reflectedLaw (treePatching _)

theorem recover_composition :
    Composition.pull local_lawful patch_square.{u} =
      (PatchInput.compose (toUnit V) local_lawful).onTrees liftedLaw :=
  recover_local_large reflected reflected_small reflectedLaw (treePatching _)

theorem empty (x : Value V.{u} zero one) :
    let h := SmoothOpenSite.finite_topology_le _ empty_cover
    let y := patching.inverse ⊥ h x
    y (Cube.endpoint _ false) = atLabel patchMap (Covered.unit (toUnit V) ⟨⊥, h, x⟩) ∧
      y (Cube.endpoint _ true) = x :=
  ⟨patching.zero _ _ _, patching.one _ _ _⟩

theorem joint (x : Value V.{u} (op (op line)) one) :
    let S := principalSieve line lineOpens
    let h := SmoothOpenSite.finite_topology_le _ line_cover
    let y := patching.inverse S h x
    y (Cube.endpoint _ false) = atLabel patchMap (Covered.unit (toUnit V) ⟨S, h, x⟩) ∧
      y (Cube.endpoint _ true) = x :=
  ⟨patching.zero _ _ _, patching.one _ _ _⟩

end Examples.SmoothLocalPatch
