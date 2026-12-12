import SquareKit.Internal.Cubical.SmoothConstantKL
import SquareKit.Internal.Cubical.SmoothSectionPatch
import SquareKit.Internal.Cubical.SmoothSectionComposition
import Examples.SmoothIndexedTree

/-! The mixed exponential admits the local operations and recovers the affine coefficients. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothConstantKL
open CategoryTheory Opposite SquareKit SquareKit.Cubical SmoothModes IndexedTree ConstantCube
open SmoothPresentationSite SmoothGeometricSite SmoothIndexedTree
local notation "R" => SmoothOpenSite.scalar
local notation "D" => SmoothOpenSite.infinitesimal

abbrev filled := SectionSpace.compose_lawful (toUnit (lift D)) (ConstantCube.compose_lawful (D).obj)
  (ConstantCube.compose_lawful (R).obj)
def patched : Patching (Projection.ofMap (ConstantCube.exp D R).hom) :=
  SectionSpace.patching (localPatch R) (toUnit (lift D)) (toUnit (lift D))

theorem coefficients (X : Code) (I : Cubeᵒᵖ)
    (s : Value (ConstantCube.exp D R).left (op (op X)) I) (d : (D).obj.obj (op (op X))) :
    useAt s d = (atLabel affineIso.inv s).1 + (atLabel affineIso.inv s).2 * d.val :=
  (ConstantCube.beta s d).symm.trans (SmoothGeometricKL.evaluation_extract X d (readAt s))

theorem empty (x : Value (lift R) zero one) :
    let h := SmoothOpenSite.finite_topology_le _ empty_cover
    (localPatch R).patch h _ _ (PatchOver.unit (Projection.ofMap (toUnit (lift R))) ⊥ x) = x :=
  ((localPatch R).zero _ _ x).symm

theorem joint (x : Value (lift R) (op (op line)) one) :
    let S := principalSieve line lineOpens
    let h := SmoothOpenSite.finite_topology_le _ line_cover
    (localPatch R).patch h _ _ (PatchOver.unit (Projection.ofMap (toUnit (lift R))) S x) = x :=
  ((localPatch R).zero _ _ x).symm
end Examples.SmoothConstantKL
