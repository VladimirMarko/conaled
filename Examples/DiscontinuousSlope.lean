import Applications.AD.EditGroupoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-! Line limits at every base can coexist with a discontinuous family of slopes. -/
noncomputable section
namespace Examples.DiscontinuousSlope
open Filter Topology Applications.AD Real

def wave (x : ℝ) := x^2 * sin x⁻¹

theorem origin : HasDerivAt wave 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := {0}ᶜ) (continuous_abs.tendsto (0:ℝ)))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h
  simp only [wave, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  by_cases hx : x = 0
  · simp [hx]
  rw [← mul_assoc, show x⁻¹ * x^2 = x by field_simp, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (abs_sin_le_one _)

theorem regular {x : ℝ} (h : x ≠ 0) :
    HasDerivAt wave (2*x*sin x⁻¹ - cos x⁻¹) x := by
  convert ((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).inv h).sin using 1
  · rfl
  simp
  field_simp
  ring

def exampleMap : DMap ℝ ℝ where
  primal := wave
  derivative := fderiv ℝ wave
  correct x := by
    by_cases h : x = 0
    · subst x; exact origin.differentiableAt.hasFDerivAt
    exact (regular h).differentiableAt.hasFDerivAt

example (x u : ℝ) :
    Tendsto (fun t => (exampleMap.secant t).change x u) (𝓝[≠] 0)
      (𝓝 (exampleMap.derivative x u)) := exampleMap.secant_limit _ _

theorem discontinuous :
    ¬ ContinuousAt (fun p : ℝ × ℝ × ℝ => (exampleMap.secant p.1).change p.2.1 p.2.2)
      (0,0,1) := by
  intro h
  let seq (n : ℕ) := ((n:ℝ) * (2*π))⁻¹
  have hs : Tendsto seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have h0 := h.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (hs.prodMk_nhds tendsto_const_nhds))
  have eq (x : ℝ) : (exampleMap.secant 0).change x 1 = deriv wave x := by
    simp only [DMap.secant, ite_true]; rfl
  change Tendsto (fun n => (exampleMap.secant 0).change (seq n) 1) atTop
    (𝓝 ((exampleMap.secant 0).change 0 1)) at h0
  simp only [eq, origin.deriv] at h0
  have hm : Tendsto (fun n => deriv wave (seq n)) atTop (𝓝 (-1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hz : seq n ≠ 0 := by unfold seq; positivity
    have hsin := Real.sin_add_nat_mul_two_pi 0 n
    rw [zero_add, sin_zero] at hsin
    rw [(regular hz).deriv, show (seq n)⁻¹ = _ from inv_inv _, hsin, Real.cos_nat_mul_two_pi]
    ring
  exact (by norm_num : (0:ℝ) ≠ -1) (tendsto_nhds_unique h0 hm)

end Examples.DiscontinuousSlope
