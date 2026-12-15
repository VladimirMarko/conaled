import Applications.Orbifolds.FormalTangents
import SquareKit.WeilRestriction

/-! The two-axis calculation on represented lines over a variable smooth parameter. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Orbifolds.WeilAxes
open CategoryTheory SquareKit SmoothPresentationSite EuclideanOpen FormalOpen
open FormalTangents WeilTensor TensorProduct

local instance finite (V : Type) [AddCommGroup V] [Module ℝ V] [Module ℝᵐᵒᵖ V]
    [IsCentralScalar ℝ V] [Module.Finite ℝ V] : Module.Finite ℝ (TrivSqZeroExt ℝ V) :=
  Module.Finite.of_injective ((TrivSqZeroExt.fstHom ℝ ℝ V).toLinearMap.prod
    (TrivSqZeroExt.sndHom ℝ V)) (fun _ _ h =>
      TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

variable (U : Domain)
abbrev scalars := Carrier (code U)
abbrev plane := over U (squareZero (ℝ × ℝ)) (presentation (ℝ × ℝ))
abbrev axis := over U (squareZero ℝ) (presentation ℝ)

abbrev leg (φ : TrivSqZeroExt ℝ (ℝ × ℝ) →ₐ[ℝ] DualNumber ℝ) : axis U ⟶ plane U :=
  vary U (squareZero _) (presentation _) (squareZero _) (presentation _) φ

abbrev common := TensorPullback.extend (scalars U) residue

def comparison : (plane U ⟶ line) ≃ (common U).pullback (common U) :=
  (family U (squareZero _) (presentation _)).trans
    (TensorPullback.equiv axes_commute
      (TensorPullback.bijective_of_flat (S := scalars U) axes_commute axes_pullback)).toEquiv

theorem legs (x : plane U ⟶ line) :
    (comparison U x).val =
      (family U (squareZero ℝ) (presentation ℝ) (leg U leftAxis ≫ x),
       family U (squareZero ℝ) (presentation ℝ) (leg U rightAxis ≫ x)) := by
  unfold leg
  rw [family_vary,family_vary]
  rfl

theorem constantParameter (s : scalars U) :
    comparison U ((family U (squareZero (ℝ × ℝ)) (presentation (ℝ × ℝ))).symm
      (s ⊗ₜ[ℝ] 1)) = algebraMap (scalars U) ((common U).pullback (common U)) s := by
  unfold comparison
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  exact TensorPullback.parameter axes_commute s

end Orbifolds.WeilAxes
