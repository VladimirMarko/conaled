import Applications.Orbifold.DiskIntegral
import Examples.DiskDescent
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Compactly supported disk integration and a missing-Jacobian control. -/
noncomputable section
namespace Examples.DiskIntegral
open MeasureTheory Orbifold.DiskAtlas Orbifolds.QuarterTurn
open SquareKit.FrameSections Examples.DiskDescent
open scoped ContDiff

/-- At every atlas point the integrated coefficient is the actual readout
of the associated density section. -/
theorem weighted_at (x : Chart) (f : ℂ → ℝ) :
    weighted (label x) f (coordinate x) =
      f (point x) * read derivative density densitySection x := by
  rw [weighted, localDensity_at, read_density, coordinate,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')]

/-- A smooth test function with compact support strictly inside the disk
gives two integrable representatives of the same integral. -/
theorem chart_integral {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball 0 1) :
    IntegrableOn (fun z => f z * (4 / (1 - ‖z‖^2)^2)) (Metric.ball 0 1) volume ∧
    IntegrableOn (fun u => f (2*u) * (16 / (1 - 4*‖u‖^2)^2)) (Metric.ball 0 (1/2)) volume ∧
    (∫ z in Metric.ball 0 1, f z * (4 / (1 - ‖z‖^2)^2)) =
      ∫ u in Metric.ball 0 (1/2), f (2*u) * (16 / (1 - 4*‖u‖^2)^2) := by
  obtain ⟨h₁,h₂⟩ := integrable_weighted hf.continuous hc hs
  rw [← funext (weighted_unit f), ← funext (weighted_half f)]
  exact ⟨h₁,h₂,integral_weighted f⟩

def test : ContDiffBump (0 : ℂ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

theorem test_smooth : ContDiff ℝ ∞ (test : ℂ → ℝ) := test.contDiff

theorem test_support : tsupport (test : ℂ → ℝ) ⊆ Metric.ball 0 1 := by
  rw [test.tsupport_eq]
  exact Metric.closedBall_subset_ball (by norm_num [test])

theorem positive : 0 < ∫ z in Metric.ball 0 1, weighted false test z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply (continuous_weighted test_smooth.continuous test_support).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (compact_weighted test.hasCompactSupport) _ (x := 0)
    · rw [weighted_unit, test.one_of_mem_closedBall (Metric.mem_closedBall_self test.rIn_pos.le)]
      norm_num
    · intro z
      rw [weighted_unit]
      exact mul_nonneg test.nonneg (div_nonneg (by norm_num) (sq_nonneg _))
  · intro z hz
    have h : z ∉ tsupport (test : ℂ → ℝ) := fun h => hz (test_support h)
    rw [weighted_unit, (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds, Pi.zero_apply, zero_mul]

/-- Treating the density as a scalar loses a factor of four, even for a
smooth nonnegative test function supported well inside the disk. -/
theorem missing_jacobian :
    let correct := ∫ z in Metric.ball 0 1, weighted false test z
    let scalar := ∫ u in Metric.ball 0 (1/2), weighted false test (2*u)
    correct = 4 * scalar ∧ scalar < correct := by
  dsimp only
  have h : (∫ z in Metric.ball 0 1, weighted false test z) =
      4 * ∫ u in Metric.ball 0 (1/2), weighted false test (2*u) := by
    rw [integral_weighted, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro u _
    dsimp only
    rw [weighted_half, weighted_unit, norm_mul, Complex.norm_ofNat]
    ring
  exact ⟨h, by linarith [positive]⟩

end Examples.DiskIntegral
