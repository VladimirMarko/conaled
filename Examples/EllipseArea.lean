import Applications.Orbifold.EllipseArea
import Examples.QuotientArea

/-! A noncentral control and a positive observable detecting the inverse Jacobian. -/
noncomputable section
namespace Examples.EllipseArea
open MeasureTheory Orbifold.EllipseArea Orbifolds.QuarterTurn SquareKit QuotientArea
open scoped ENNReal ContDiff

theorem labels : Nat.card C4 = 4 ∧ ∀ g : C4, g • diskEllipse origin = diskEllipse origin := by
  refine ⟨card_C4, fun g => ?_⟩
  have he : g • origin = origin :=
    MulAction.mem_stabilizer_iff.mp (by rw [origin_stabilizer]; trivial)
  exact (diskEllipse_equivariant g origin).symm.trans (congrArg diskEllipse he)

theorem factor_invariant (g : C4) (y : Ellipse) : factor (g • y) = factor y := by
  obtain ⟨x,rfl⟩ := diskEllipse.surjective y
  erw [← diskEllipse_equivariant g x, factor_eq, factor_eq,
    diskEllipse.symm_apply_apply, diskEllipse.symm_apply_apply, Orbifold.QuotientArea.factor_invariant]

theorem radius_changes :
    ‖(quarterTurn • diskEllipse half : Ellipse).val‖ ≠ ‖(diskEllipse half : ℂ)‖ := by
  rw [ellipse_quarterTurn_coordinates]
  intro h
  have e := congrArg (fun t : ℝ => t ^ 2) h
  change ‖ellipseQuarterTurn (stretch half)‖ ^ 2 = ‖stretch half‖ ^ 2 at e
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at e
  norm_num [ellipseQuarterTurn, half] at e

def test (z : ℂ) := radial (stretch.symm z)

theorem test_smooth : ContDiff ℝ ∞ test := radial_smooth.comp stretch.symm.contDiff

theorem test_compact : HasCompactSupport test := by
  have hc : HasCompactSupport radial :=
    (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset (isClosed_tsupport _) radial_support
  exact hc.comp_homeomorph stretch.symm.toHomeomorph

theorem invariant (g : C4) (y : Ellipse) : test (g • y : Ellipse) = test y := by
  obtain ⟨x,rfl⟩ := diskEllipse.surjective y
  erw [← diskEllipse_equivariant g x]
  change radial (stretch.symm (stretch (g • x : Disk))) = radial (stretch.symm (stretch x))
  simp only [ContinuousLinearEquiv.symm_apply_apply, radial_invariant]

def observable := FiniteQuotient.descend C4 (fun y : Ellipse => test y) invariant

theorem positive : Integrable observable quotient ∧ 0 < ∫ y, observable y ∂quotient := by
  have h : observable ∘ comparison =
      FiniteQuotient.descend C4 (fun x : Disk => radial x) radial_invariant := by
    ext q
    induction q using Quotient.inductionOn with
    | _ x =>
      change radial (stretch.symm (stretch x)) = radial x
      rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [← comparison_preserving.integrable_comp_emb comparison.measurableEmbedding,
    ← integral observable]
  change Integrable _ _ ∧ 0 < ∫ x, (observable ∘ comparison) x ∂Orbifold.QuotientArea.quotient
  rw [h]
  exact radial_quotient

/-- Leaving the disk coefficient unchanged in the new coordinates. -/
def uncorrected := FiniteQuotient.measure C4
  (planar.withDensity fun y => Orbifold.QuotientArea.factor (diskEllipse.symm y))

theorem wrong_scale : uncorrected = (2 : ℝ≥0∞) • quotient := by
  have hf : Measurable factor := by
    simp_rw [show factor = _ from funext factor_eq]
    exact measurable_const.mul (Orbifold.QuotientArea.factor_measurable.coe_nnreal_ennreal.comp
      diskEllipse.symm.continuous.measurable)
  have he : (fun y : Ellipse => (Orbifold.QuotientArea.factor (diskEllipse.symm y) : ℝ≥0∞)) =
      (2 : ℝ≥0∞) • factor := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, factor_eq, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  unfold uncorrected quotient FiniteQuotient.measure area
  rw [he, withDensity_smul _ hf, Measure.map_smul _ measurable_quotient_mk''.aemeasurable,
    smul_comm]

/-- The determinant is two because only the real axis is stretched.
Uniform doubling in both coordinates would give four. Both orbit measures
use the same divisor, including the stabilizer at the origin. -/
theorem missing_jacobian :
    (∫ y, observable y ∂uncorrected) = 2 * ∫ y, observable y ∂quotient ∧
    (∫ y, observable y ∂quotient) < ∫ y, observable y ∂uncorrected := by
  rw [wrong_scale, integral_smul_measure]
  norm_num [smul_eq_mul]
  linarith [positive.2]

end Examples.EllipseArea
