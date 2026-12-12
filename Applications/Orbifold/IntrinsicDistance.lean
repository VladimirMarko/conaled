import Applications.Orbifold.CheckedMotion
import Applications.Orbifold.DiskConnection
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! Intrinsic position error in the Poincaré disk. -/
noncomputable section
namespace Orbifold.DiskConnection
open Real
open scoped UpperHalfPlane ComplexConjugate

/-- The disk formula is used only on the open disk. -/
def hyperbolicDist (z w : ℂ) : ℝ := 2 * arsinh (‖z-w‖ / √(gap z * gap w))

theorem metric_factor (z v : ℂ) :
    metric z v v = (2 * ‖v‖ / gap z)^2 := by
  rw [metric, div_pow, mul_pow, Complex.sq_norm]
  simp [Complex.mul_re, Complex.normSq_apply]
  ring

private theorem sub_ne {z : ℂ} (hz : 0 < gap z) : 1 - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h] at hz
  simp [gap] at hz

private theorem cayley_im (z : ℂ) :
    (Complex.I * (1+z) / (1-z)).im = gap z / Complex.normSq (1-z) := by
  simp [gap, Complex.div_im, Complex.normSq_apply]
  ring

def cayley (z : ℂ) (hz : 0 < gap z) : ℍ :=
  ⟨Complex.I * (1+z) / (1-z), by
    rw [cayley_im]
    exact div_pos hz (Complex.normSq_pos.mpr (sub_ne hz))⟩

/-- The same normalization as Mathlib's hyperbolic upper half-plane. -/
theorem dist_cayley {z w : ℂ} (hz : 0 < gap z) (hw : 0 < gap w) :
    dist (cayley z hz) (cayley w hw) = hyperbolicDist z w := by
  have hp := mul_pos hz hw
  have hn := sub_ne hz
  have hm := sub_ne hw
  have hd : (cayley z hz : ℂ) - (cayley w hw : ℂ) =
      2 * Complex.I * (z-w) / ((1-z)*(1-w)) := by
    change Complex.I * (1+z) / (1-z) - Complex.I * (1+w) / (1-w) = _
    field_simp
    ring
  unfold hyperbolicDist
  rw [UpperHalfPlane.dist_eq_iff_eq_sq_sinh (mul_nonneg (by norm_num)
    (arsinh_nonneg_iff.mpr (by positivity))), mul_div_cancel_left₀ _ two_ne_zero,
    sinh_arsinh, dist_eq_norm, hd, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_ofNat, div_pow, div_pow, sq_sqrt hp.le]
  change _ / (4 * (Complex.I * (1+z) / (1-z)).im * (Complex.I * (1+w) / (1-w)).im) = _
  rw [cayley_im, cayley_im, ← Complex.sq_norm, ← Complex.sq_norm]
  have h1 := norm_ne_zero_iff.mpr hn
  have h2 := norm_ne_zero_iff.mpr hm
  field_simp
  ring

theorem hyperbolicDist_le {z w : ℂ} {r e : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) (he : ‖z-w‖ ≤ e) :
    hyperbolicDist z w ≤ 2 * e / (1-r^2) := by
  have hg : 0 < 1-r^2 := by nlinarith
  have bound : ∀ v : ℂ, ‖v‖ ≤ r → 1-r^2 ≤ gap v := by
    intro v hv
    rw [gap, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg v]
  have hprod := mul_le_mul (bound z hz) (bound w hw) hg.le (hg.le.trans (bound z hz))
  have hroot : 1-r^2 ≤ √(gap z * gap w) :=
    (le_sqrt hg.le ((mul_nonneg hg.le hg.le).trans hprod)).mpr (by rwa [pow_two])
  rw [hyperbolicDist, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← sinh_le_sinh, sinh_arsinh]
  exact (div_le_div₀ ((norm_nonneg _).trans he) he hg hroot).trans
    (self_le_sinh_iff.mpr (div_nonneg ((norm_nonneg _).trans he) hg.le))

theorem half_disk {z w : ℂ} {e : ℝ} (hz : ‖z‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2)
    (he : ‖z-w‖ ≤ e) : hyperbolicDist z w ≤ (8/3)*e := by
  refine (hyperbolicDist_le (by norm_num) (by norm_num) hz hw he).trans_eq ?_
  ring

@[simp] theorem hyperbolicDist_self (z : ℂ) : hyperbolicDist z z = 0 := by
  simp [hyperbolicDist]

/-- Along the real diameter, arbitrarily small coordinate errors can keep
a fixed positive intrinsic separation. -/
theorem near_boundary {h : ℝ} (hh : 0 < h) (hs : h ≤ 1/2) :
    let z : ℂ := ↑(1-h)
    let w : ℂ := ↑(1-2*h)
    0 < gap z ∧ 0 < gap w ∧ ‖z-w‖ = h ∧
      2 * arsinh (1/3) ≤ hyperbolicDist z w := by
  dsimp only
  have hz : gap ((1-h : ℝ) : ℂ) = 2*h-h^2 := by simp [gap, Complex.normSq_apply]; ring
  have hw : gap ((1-2*h : ℝ) : ℂ) = 4*h-4*h^2 := by simp [gap, Complex.normSq_apply]; ring
  have hd : ‖((1-h : ℝ) : ℂ) - ((1-2*h : ℝ) : ℂ)‖ = h := by
    rw [← Complex.ofReal_sub, show 1-h-(1-2*h) = h by ring, Complex.norm_of_nonneg hh.le]
  rw [hyperbolicDist, hd, hz, hw]
  have h1 : 0 < 2*h-h^2 := by nlinarith
  have h2 : 0 < 4*h-4*h^2 := by nlinarith
  refine ⟨h1, h2, rfl, mul_le_mul_of_nonneg_left (arsinh_le_arsinh.mpr ?_) (by norm_num)⟩
  rw [le_div_iff₀ (sqrt_pos.mpr (mul_pos h1 h2))]
  have h3 : √((2*h-h^2)*(4*h-4*h^2)) ≤ 3*h := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul (show 2*h-h^2 ≤ 2*h by nlinarith)
      (show 4*h-4*h^2 ≤ 4*h by nlinarith) h2.le (by positivity)).trans (by nlinarith)
  linarith

end Orbifold.DiskConnection

namespace Orbifold.DiskTransport.Numerical
open DiskConnection

/-- Only positions are compared. Frames at different points need a separate
identification. The bound uses the updated error budget of the accepted step. -/
theorem checkedStep_position {c : Tick} {q r : Packet} {p : Pose}
    (h : checkedStep c q = some r) (hp : Approx q p) :
    hyperbolicDist r.state.position.decode (c.decode.finish p).a ≤
      (8/3) * (budget c.duration q.error : ℝ) := by
  obtain ⟨ha, hn, he⟩ := checkedStep_correct_domain h hp
  have hb : r.error = budget c.duration q.error := by
    unfold checkedStep at h
    split at h
    · cases h
      rfl
    · contradiction
  rw [← hb]
  exact half_disk hn.1 he.1 ((norm_fst_le (r.state.decode - coordinates (c.decode.finish p))).trans ha)

end Orbifold.DiskTransport.Numerical
