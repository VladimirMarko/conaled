import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Applications.AD.EditGroupoid
import Applications.AD.MixedPartitions

/-! Two scales act on two directions. The corner includes the transported input. -/
noncomputable section
set_option autoImplicit false
namespace Applications.AD.Rectangle
open scoped ContDiff
open SquareKit.SmoothAlgebra SecondOrder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) {s t : ℝ}

def step (s : ℝ) (p : E × E) : F :=
  ((DMap.ofSmooth f hf).secant s).change p.1 p.2

theorem zero (p : E × E) : step hf 0 p = fderiv ℝ f p.1 p.2 := by
  simp [step, DMap.ofSmooth, DMap.secant]

theorem nonzero (hs : s ≠ 0) (p : E × E) :
    step hf s p = s⁻¹ • (f (p.1 + s • p.2) - f p.1) := by
  simp [step, DMap.ofSmooth, DMap.secant, hs]

theorem smooth (s : ℝ) : ContDiff ℝ ∞ (step hf s) := by
  by_cases h : s = 0
  · subst s
    simp_rw [show step hf 0 = _ from funext (zero hf)]
    exact hf.contDiff_fderiv_apply (by simp)
  rw [show step hf s = _ from funext (nonzero hf h)]
  exact contDiff_const.smul ((hf.comp (contDiff_fst.add (contDiff_const.smul contDiff_snd))).sub
    (hf.comp contDiff_fst))

def mixed (s t : ℝ) (x u v w : E) : F := step (smooth hf s) t ((x,u),(v,w))

theorem corners (hs : s ≠ 0) (ht : t ≠ 0) (x u v w : E) :
    mixed hf s t x u v w =
      (s*t)⁻¹ • (f (x + s • u + t • v + (s*t) • w) -
        f (x + t • v) - (f (x + s • u) - f x)) := by
  have h : x + t • v + s • (u + t • w) = x + s • u + t • v + (s*t) • w := by
    rw [smul_add, smul_smul]
    abel
  simp only [mixed, nonzero _ ht, nonzero _ hs, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, h, ← smul_sub, smul_smul, mul_inv_rev]

theorem both_zero (x u v w : E) :
    mixed hf 0 0 x u v w = second f x v u + fderiv ℝ f x w := by
  rw [mixed, zero, show step hf 0 = _ from funext (zero hf)]
  have h := ((lift_smooth f hf).differentiable (by simp) (x,u)).hasFDerivAt.snd.fderiv
  change fderiv ℝ (fun p => (lift f hf p).2) (x,u) (v,w) = _
  rw [h]
  exact congrArg (fun z => z.2.2) (twice_formula f hf x u v w)

theorem one_zero (hs : s ≠ 0) (x u v w : E) :
    mixed hf s 0 x u v w = mixed hf 0 s x v u w := by
  unfold mixed
  rw [zero, nonzero _ hs, show step hf s = _ from funext (nonzero hf hs)]
  have h := hf.differentiable (by simp)
  let L := ContinuousLinearMap.fst ℝ E E + s • ContinuousLinearMap.snd ℝ E E
  have hd := (((h _).hasFDerivAt.comp (x,u) L.hasFDerivAt).sub
    ((h _).hasFDerivAt.comp (x,u) (ContinuousLinearMap.fst ℝ E E).hasFDerivAt)).const_smul s⁻¹
  erw [hd.fderiv]
  rw [zero, zero]
  rfl

theorem flip (s t : ℝ) (x u v w : E) :
    mixed hf s t x u v w = mixed hf t s x v u w := by
  by_cases hs : s = 0
  · subst s
    by_cases ht : t = 0
    · subst t
      rw [both_zero, both_zero]
      exact congrArg (· + fderiv ℝ f x w) (hf.contDiffAt.isSymmSndFDerivAt (by simp) v u)
    exact (one_zero hf ht x v u w).symm
  by_cases ht : t = 0
  · subst t
    exact one_zero hf hs x u v w
  rw [corners hf hs ht, corners hf ht hs, mul_comm t s, add_right_comm x (t • v) (s • u)]
  congr 1
  abel

/-- The two independent limits can be taken in either order. -/
theorem second_limit (s : ℝ) (x u v w : E) :
    Filter.Tendsto (fun t => mixed hf s t x u v w) (nhdsWithin 0 {0}ᶜ)
      (nhds (mixed hf s 0 x u v w)) := by
  rw [mixed, zero]
  exact (DMap.ofSmooth _ (smooth hf s)).secant_limit _ _

theorem first_limit (t : ℝ) (x u v w : E) :
    Filter.Tendsto (fun s => mixed hf s t x u v w) (nhdsWithin 0 {0}ᶜ)
      (nhds (mixed hf 0 t x u v w)) := by
  simp_rw [flip hf _ t x u v w]
  exact second_limit hf t x v u w

theorem probe {n : ℕ} (g : Operation n) (x u v w : Fin n → ℝ) :
    mixed g.property 0 0 x u v w =
      DualTower.top (DualTower.run 2 g (MixedEvaluation.pack x u v w)) := by
  rw [flip, both_zero]
  exact ((DualTower.top_partitions (n := 2) g (MixedEvaluation.pack x u v w)).trans
    (DualTower.partitions_mixed g x u v w)).symm

open Filter Topology

/-- Joint continuity at the zero scale. Strict differentiability controls
nonzero scales uniformly as the base moves. Continuity of Df handles zero. -/
theorem joint (x u : E) :
    ContinuousAt (fun p : ℝ × E × E => step hf p.1 p.2) (0,x,u) := by
  let a : ℝ × E × E := (0,x,u)
  let L := fderiv ℝ f x
  have H : HasStrictFDerivAt f L x := hf.contDiffAt.hasStrictFDerivAt (by simp)
  have hpair : Tendsto (fun p : ℝ × E × E => (p.2.1 + p.1 • p.2.2,p.2.1))
      (𝓝 a) (𝓝 (x,x)) := by
    have h : Continuous (fun p : ℝ × E × E => (p.2.1 + p.1 • p.2.2,p.2.1)) := by fun_prop
    simpa [a] using h.tendsto a
  have hz : Continuous (fun p : ℝ × E × E => fderiv ℝ f p.2.1 p.2.2) :=
    ((hf.continuous_fderiv (by simp)).comp (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd)
  have hl : Continuous (fun p : ℝ × E × E => L p.2.2) := by fun_prop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := half_pos hε
  have hb : 0 < ‖u‖ + 1 := by positivity
  let c := ε / 2 / (‖u‖ + 1)
  have hc : 0 < c := div_pos hp hb
  have hnorm : Continuous (fun p : ℝ × E × E => ‖p.2.2‖) := by fun_prop
  filter_upwards [hpair.eventually (H.isLittleO.bound hc),
    (hnorm.tendsto a).eventually (gt_mem_nhds (show ‖u‖ < ‖u‖ + 1 by linarith)),
    (Metric.tendsto_nhds.mp (hz.tendsto a)) ε hε,
    (Metric.tendsto_nhds.mp (hl.tendsto a)) _ hp] with p hd hu hzero hclose
  rw [zero]
  by_cases h : p.1 = 0
  · rw [h, zero]
    exact hzero
  apply lt_of_le_of_lt (dist_triangle _ (L p.2.2) _)
  apply lt_of_lt_of_eq (add_lt_add _ hclose) (add_halves ε)
  have hd' : ‖f (p.2.1 + p.1 • p.2.2) - f p.2.1 - p.1 • L p.2.2‖ ≤ c * (‖p.1‖ * ‖p.2.2‖) := by
    simpa only [add_sub_cancel_left, map_smul, norm_smul] using hd
  rw [dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ (norm_nonneg p.1)
  rw [← norm_smul, smul_sub, nonzero _ h, smul_inv_smul₀ h]
  refine hd'.trans_lt ?_
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr h)
  exact (mul_lt_mul_of_pos_left hu hc).trans_eq (div_mul_cancel₀ _ hb.ne')

end Applications.AD.Rectangle
