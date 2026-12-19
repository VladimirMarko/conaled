import SquareKit.Internal.Cubical.SmoothConstantTranspose
import Examples.SmoothConstantKL

/-! The direct affine KL map is the section transpose of its body.
Verify its inverse, parameter substitution and derivative extraction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothAffineTranspose
open CategoryTheory SquareKit Cubical.SmoothModes IndexedTree ConstantCube SheafRelation
local notation "R" => SmoothOpenSite.scalar
local notation "D" => SmoothOpenSite.infinitesimal
local notation "aff" => SmoothOpenSite.affineBody

theorem evaluate :
    (transpose (SheafFunction.evaluation D R)).left = (comparison D R).inv ∧
    (transpose aff).left ≫ (comparison D R).hom = embed.map SmoothOpenSite.kl.hom.hom :=
  ⟨transpose_evaluation D R, transpose_read aff⟩

theorem affine : (transpose aff).left = affineIso.hom := transpose_curry aff

theorem recovery :
    (transpose aff).left ≫ affineIso.inv = 𝟙 _ ∧
    affineIso.inv ≫ (transpose aff).left = 𝟙 _ := by
  rw [affine]
  exact ⟨affineIso.hom_inv_id, affineIso.inv_hom_id⟩

theorem coefficients {P : Obj} (g : P ⟶ product R R) :
    (transpose (SheafFunction.parameterMap D g ≫ aff)).left ≫ affineIso.inv = embed.map g.hom := by
  rw [transpose_pre, Category.assoc, recovery.1]
  exact Category.comp_id _

theorem from_function {P : Obj} (h : P ⟶ SmoothOpenSite.functions) :
    (transpose (SheafFunction.uncurry h)).left ≫ affineIso.inv =
      embed.map (h ≫ SmoothOpenSite.kl.inv).hom := by
  rw [transpose_uncurry, Category.assoc]
  change _ ≫ (comparison D R).inv ≫ (comparison D R).hom ≫ _ = _
  rw [← Category.assoc (comparison D R).inv, Iso.inv_hom_id, Category.id_comp]
  exact (embed.map_comp h.hom SmoothOpenSite.kl.inv.hom).symm

theorem derivative (f : R ⟶ R) :
    (transpose (SmoothGeometricDerivative.increment f)).left ≫ affineIso.inv ≫
      embed.map (snd R R).hom = embed.map (SmoothOpenSite.derivative f).hom := by
  rw [transpose_curry]
  exact ConstantCube.derivative f

end Examples.SmoothAffineTranspose
