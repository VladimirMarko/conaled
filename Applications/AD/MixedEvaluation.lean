import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Applications.Orbifolds.MixedProbe
import SquareKit.SmoothDualExtension
import Applications.AD.SecondOrder

/-! Two independent directions evaluate the twice lifted tangent map. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Applications.AD.MixedEvaluation
open SquareKit.SmoothAlgebra Orbifolds.MixedProbe SecondOrder
open scoped ContDiff
attribute [local instance] DualExtension.smoothStructure
variable {m n : ℕ}

def pack (x u v w : Fin n → ℝ) (i : Fin n) : W :=
  ⟨⟨x i,u i⟩,⟨v i,w i⟩⟩

def coeff (z : W) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((z.fst.fst,z.fst.snd),z.snd.fst,z.snd.snd)

theorem evaluation (f : Operation n) (z : Fin n → W) :
    augmentation.eval z f = DualExtension.operation f z :=
  augmentation.agrees z f

theorem compose (f : Operation n) (g : Fin n → Operation m) (z : Fin m → W) :
    augmentation.eval z (substitute f g) =
      augmentation.eval (fun i => augmentation.eval z (g i)) f := by
  simp only [augmentation.agrees]
  exact Structure.substitute _ _ _

private theorem real_diff (f : Operation n) (x u : Fin n → ℝ) :
    differential f x u = fderiv ℝ f.val x u :=
  (linear_coordinates _ _).symm

private theorem partial_diff (f : Operation n) (x u : Fin n → ℝ) (i : Fin n) :
    differential (derivative f i) x u = second f.val x u (Pi.single i 1) := by
  rw [real_diff]
  have hd : ContDiff ℝ ∞ (fderiv ℝ f.val) := f.property.fderiv_right (by simp)
  have h := ((hd.differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (Pi.single i (1 : ℝ)) x)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ f.val y (Pi.single i 1)) x u = _
  rw [h]
  simp [SecondOrder.second]

theorem mixed_coefficient (f : Operation n) (x u v w : Fin n → ℝ) :
    (augmentation.eval (pack x u v w) f).snd.snd =
      second f.val x u v + fderiv ℝ f.val x w := by
  rw [evaluation]
  change (∑ i, (DualExtension.operation (derivative f i)
    (fun j => ⟨x j,u j⟩) * (pack x u v w i).snd)).snd = _
  rw [TrivSqZeroExt.snd_sum, linear_coordinates (fderiv ℝ f.val x) w,
    show second f.val x u v = _ from linear_coordinates (fderiv ℝ (fderiv ℝ f.val) x u) v,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ f.val x (Pi.single i 1) * w i + differential (derivative f i) x u * v i = _
  rw [partial_diff,add_comm]
  rfl

theorem tangent (f : Operation n) (x u v w : Fin n → ℝ) :
    coeff (augmentation.eval (pack x u v w) f) =
      twice f.val f.property ((x,u),(v,w)) := by
  rw [twice_formula]
  have h : SecondOrder.second f.val x v u = SecondOrder.second f.val x u v :=
    f.property.contDiffAt.isSymmSndFDerivAt (by simp) v u
  rw [h]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (mixed_coefficient f x u v w))
  · rw [evaluation]
    rfl
  · rw [evaluation]
    exact real_diff f x u
  · rw [evaluation]
    change (∑ i, (DualExtension.operation (derivative f i)
      (fun j => ⟨x j,u j⟩) * (pack x u v w i).snd)).fst = _
    rw [TrivSqZeroExt.fst_sum]
    exact real_diff f x v

theorem diagonal (f : Operation n) (x v w : Fin n → ℝ) :
    coeff (augmentation.eval (pack x v v ((2 : ℝ) • w)) f) =
      encode (jet f.val x v w) := by
  rw [tangent]
  exact twice_encode f.val f.property (x,v,w)

end Applications.AD.MixedEvaluation
