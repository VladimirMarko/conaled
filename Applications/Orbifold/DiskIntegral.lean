import Applications.Orbifold.DiskAtlas
import Mathlib.MeasureTheory.Function.Jacobian

/-! Ordinary integration against the disk density. The measure is Lebesgue
volume on the real plane ℂ. This compares two charts on the same disk.
Any normalization for a finite group action is a separate operation. -/
noncomputable section
namespace Orbifold.DiskAtlas
open MeasureTheory Orbifolds.QuarterTurn
open scoped ContDiff

/-- Weight a physical test function in either coordinate chart. -/
def weighted (b : Bool) (f : ℂ → ℝ) (u : ℂ) :=
  f ((scale b : ℂ) * u) * localDensity b u

theorem weighted_unit (f : ℂ → ℝ) (z : ℂ) :
    weighted false f z = f z * (4 / (1 - ‖z‖^2)^2) := by
  simp [weighted, localDensity, scale, DiskConnection.gap, Complex.normSq_eq_norm_sq]

theorem weighted_half (f : ℂ → ℝ) (u : ℂ) :
    weighted true f u = f (2*u) * (16 / (1 - 4*‖u‖^2)^2) := by
  norm_num [weighted, localDensity, scale, DiskConnection.gap, Complex.normSq_eq_norm_sq, norm_mul]
  ring_nf; simp

variable {f : ℂ → ℝ}

/-- Outside the topological support the product vanishes on a neighborhood,
including at the boundary pole. Inside it the density is smooth. -/
theorem continuous_weighted (hf : Continuous f)
    (hs : tsupport f ⊆ Metric.ball 0 1) : Continuous (weighted false f) := by
  have he : weighted false f = f * localDensity false := by ext; simp [weighted, scale]
  rw [he, continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport f
  · have h : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hs hz
    exact hf.continuousAt.mul ((smooth_density false).continuousOn.continuousAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa [scale] using h)))
  · have h := notMem_tsupport_iff_eventuallyEq.mp hz
    exact (continuousAt_const (y := (0 : ℝ))).congr (by
      filter_upwards [h] with x hx
      simp [Pi.mul_apply, show f x = 0 from hx])

theorem compact_weighted (hc : HasCompactSupport f) : HasCompactSupport (weighted false f) := by
  rw [show weighted false f = f * localDensity false by ext; simp [weighted, scale]]
  exact hc.mul_right

/-- The coordinate change is the same linear map at every point. -/
private def zoom := (transition (refineChart origin)).toContinuousLinearEquiv

private theorem zoom_apply (u : ℂ) : zoom u = 2*u := refine_apply _ _

private theorem zoom_image :
    zoom '' Metric.ball 0 (1/2) = Metric.ball 0 1 := by
  ext z
  obtain ⟨u,rfl⟩ := zoom.surjective z
  simp only [Set.mem_image, zoom.injective.eq_iff, exists_eq_right]
  rw [Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right, zoom_apply,
    norm_mul, Complex.norm_ofNat]
  constructor <;> intro h <;> linarith

private theorem zoom_det : |zoom.toContinuousLinearMap.det| = 4 := by
  change |LinearMap.det (transition (refineChart origin)).toLinearMap| = _
  rw [det_transition, ratio_sq]
  change scale true ^ 2 / scale false ^ 2 = _
  norm_num [scale]

private theorem pull_weighted (f : ℂ → ℝ) :
    (fun u => |zoom.toContinuousLinearMap.det| • weighted false f (zoom u)) =
      weighted true f := by
  ext u
  rw [zoom_det, zoom_apply, smul_eq_mul, weighted_unit, weighted_half, norm_mul, Complex.norm_ofNat]
  ring

/-- Both chart representatives are Borel measurable on the whole plane,
including where the test function vanishes around the chart boundary. -/
theorem measurable_weighted (hf : Continuous f)
    (hs : tsupport f ⊆ Metric.ball 0 1) (b : Bool) : Measurable (weighted b f) := by
  have h := continuous_weighted hf hs
  cases b with
  | false => exact h.measurable
  | true =>
    rw [← pull_weighted]
    exact ((continuous_const (y := |zoom.toContinuousLinearMap.det|)).smul
      (h.comp zoom.continuous)).measurable

theorem integrable_weighted (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball 0 1) :
    IntegrableOn (weighted false f) (Metric.ball 0 1) volume ∧
    IntegrableOn (weighted true f) (Metric.ball 0 (1/2)) volume := by
  have h : IntegrableOn (weighted false f) (Metric.ball 0 1) volume :=
    ((continuous_weighted hf hs).integrable_of_hasCompactSupport (compact_weighted hc)).integrableOn
  refine ⟨h, ?_⟩
  rw [← zoom_image, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_ball (fun _ _ => zoom.hasFDerivAt.hasFDerivWithinAt) zoom.injective.injOn,
    pull_weighted] at h
  exact h

/-- The change-of-variables identity itself also holds under Mathlib's
zero convention for nonintegrable functions. See integrable_weighted for
the compactly supported case. -/
theorem integral_weighted (f : ℂ → ℝ) :
    ∫ z in Metric.ball 0 1, weighted false f z =
      ∫ u in Metric.ball 0 (1/2), weighted true f u := by
  rw [← zoom_image, integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_ball (fun _ _ => zoom.hasFDerivAt.hasFDerivWithinAt) zoom.injective.injOn,
    pull_weighted]

end Orbifold.DiskAtlas
