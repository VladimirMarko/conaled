import SquareKit.Internal.Cubical.SmoothConstantExponential
import SquareKit.Internal.Cubical.SmoothConstantPatch
import SquareKit.SmoothOpenKL

/-! The ordinary open-site scalar client in the mixed section display. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.ConstantCube
open CategoryTheory Opposite SmoothPresentationSite IndexedTree SmoothOpenSite SheafRelation

local notation "R" => SmoothOpenSite.scalar
local notation "D" => SmoothOpenSite.infinitesimal

def affineIso : lift (product R R) ≅ (exp D R).left :=
  embed.mapIso ((sheafToPresheaf _ _).mapIso SmoothOpenSite.kl) ≪≫ (comparison D R).symm

theorem affine_action {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value (lift (product R R)) X I) (d : (D).obj.obj X) :
    useAt (atLabel affineIso.hom x) d = SmoothOpenSite.affineBody.hom.app X (d, x) :=
  apply_curry SmoothOpenSite.affineBody x d

theorem derivative (f : R ⟶ R) :
    curry (SmoothGeometricDerivative.increment f) ≫ affineIso.inv ≫ embed.map (snd R R).hom =
      embed.map (SmoothOpenSite.derivative f).hom := by
  unfold curry affineIso
  rw [Iso.trans_inv, Iso.symm_inv, Category.assoc, ← Category.assoc _ _ (embed.map (snd R R).hom),
    ← Category.assoc (comparison D R).inv, Iso.inv_hom_id, Category.id_comp]
  rfl
end SquareKit.Cubical.SmoothModes.ConstantCube
