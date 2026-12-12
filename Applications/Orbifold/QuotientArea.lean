import SquareKit.FiniteQuotientIntegral
import Applications.Orbifold.DiskIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Hyperbolic area on the quarter-turn quotient. -/
noncomputable section
namespace Orbifold.QuotientArea
open MeasureTheory Orbifolds.QuarterTurn DiskAtlas SquareKit
open scoped NNReal ENNReal ContDiff

def planar : Measure Disk := Measure.comap Subtype.val volume

def factor (x : Disk) : ℝ≥0 :=
  ⟨coefficient (chart false x), (coefficient_pos _).le⟩

def area : Measure Disk := planar.withDensity (fun x => factor x)

theorem factor_eq (x : Disk) : (factor x : ℝ) = localDensity false x := by
  change coefficient (chart false x) = _
  rw [← localDensity_at]
  change localDensity false ((x : ℂ) / (scale false : ℂ)) = _
  simp [scale]

theorem factor_measurable : Measurable factor := by
  apply Continuous.measurable
  apply continuous_induced_rng.mpr
  change Continuous (fun x : Disk => (factor x : ℝ))
  simp_rw [factor_eq]
  apply (smooth_density false).continuousOn.comp_continuous continuous_subtype_val
  intro x
  have hx : dist (x : ℂ) 0 < 1 := x.property
  simpa [scale, dist_zero_right] using hx

theorem factor_invariant (g : C4) (x : Disk) : factor (g • x) = factor x := by
  let a : chart false x ⟶ chart false (g • x) :=
    CategoryTheory.InducedCategory.homMk (CategoryTheory.Functor.Elements.homMk g rfl)
  have h := density_overlap a
  rw [det_transition, ratio_sq] at h
  change coefficient (chart false x) =
    coefficient (chart false (g • x)) * (scale false ^ 2 / scale false ^ 2) at h
  simp [scale] at h
  exact Subtype.ext h.symm

private def rotation (g : C4) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := g.val.val * z
  invFun z := (g.val.val)⁻¹ * z
  left_inv _ := inv_mul_cancel_left₀ g.val.ne_zero _
  right_inv _ := mul_inv_cancel_left₀ g.val.ne_zero _
  map_add' := mul_add _
  map_smul' r z := by simp [Complex.real_smul, mul_left_comm]
  norm_map' z := by
    change ‖(g.val : ℂ) * z‖ = _
    rw [norm_mul, Complex.norm_eq_one_of_mem_rootsOfUnity g.property, one_mul]

theorem planar_preserving (g : C4) :
    MeasurePreserving (fun x : Disk => g • x) planar planar := by
  have hm : Measurable (fun x : Disk => g • x) :=
    ((rotation g).continuous.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hm, ?_⟩
  have hs : MeasurableSet (disk : Set ℂ) := measurableSet_ball
  apply (MeasurableEmbedding.subtype_coe hs).map_injective
  have h := (measurePreserving_subtype_coe (μa := volume) hs).map_eq
  erw [Measure.map_map measurable_subtype_coe hm]
  change planar.map (rotation g ∘ Subtype.val) = _
  erw [← Measure.map_map (rotation g).continuous.measurable measurable_subtype_coe, planar, h]
  have he : (rotation g) ⁻¹' (disk : Set ℂ) = disk := by
    ext z
    simp [disk, Metric.mem_ball]
  have hp := (rotation g).measurePreserving.restrict_preimage hs
  rw [he] at hp
  exact hp.map_eq

theorem area_preserving (g : C4) :
    MeasurePreserving (fun x : Disk => g • x) area area := by
  have hp := planar_preserving g
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs, area, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    ← hp.lintegral_comp (factor_measurable.coe_nnreal_ennreal.indicator hs),
    ← lintegral_indicator (hp.measurable hs)]
  apply lintegral_congr
  intro x
  by_cases hx : g • x ∈ s
  · simp [hx, factor_invariant]
  · simp [hx]

theorem factor_mul (f : ℂ → ℝ) (x : Disk) :
    factor x • f x = weighted false f x := by
  rw [NNReal.smul_def, smul_eq_mul, factor_eq, weighted]
  simp [scale, mul_comm]

theorem area_integral (f : ℂ → ℝ) :
    (∫ x : Disk, f x ∂area) = ∫ z in Metric.ball 0 1, weighted false f z := by
  rw [area, integral_withDensity_eq_integral_smul factor_measurable]
  simp_rw [factor_mul]
  exact integral_subtype_comap measurableSet_ball _

theorem area_integrable {f : ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball 0 1) : Integrable (fun x : Disk => f x) area := by
  rw [area, integrable_withDensity_iff_integrable_smul factor_measurable]
  simp_rw [factor_mul]
  exact (integrableOn_iff_comap_subtypeVal measurableSet_ball).mp
    (integrable_weighted hf hc hs).1

def quotient : Measure (MulAction.orbitRel.Quotient C4 Disk) :=
  FiniteQuotient.measure C4 area

/-- The orbit integral of an invariant test has the same group weight
in either chart. The chart Jacobian is already in the respective densities. -/
theorem disk_integral {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Metric.ball 0 1)
    (hi : ∀ g : C4, ∀ x : Disk, f (g • x : Disk) = f x) :
    let w := FiniteQuotient.descend C4 (fun x : Disk => f x) hi
    Integrable w quotient ∧
    (∫ y, w y ∂quotient) = (1/4) * ∫ z in Metric.ball 0 1, weighted false f z ∧
    (∫ y, w y ∂quotient) = (1/4) * ∫ u in Metric.ball 0 (1/2), weighted true f u := by
  intro w
  have hm := hf.continuous.measurable.comp (measurable_subtype_coe (p := fun z => z ∈ disk))
  refine ⟨FiniteQuotient.integrable_descend C4 hm (area_integrable hf.continuous hc hs) hi, ?_⟩
  rw [quotient, FiniteQuotient.integral C4 area w (FiniteQuotient.measurable_descend C4 hm hi)]
  change (Nat.card C4 : ℝ)⁻¹ * (∫ x : Disk, f x ∂area) = _ ∧
    (Nat.card C4 : ℝ)⁻¹ * (∫ x : Disk, f x ∂area) = _
  rw [area_integral, integral_weighted, card_C4]
  norm_num

theorem fixed (g : C4) : g • origin = origin := by
  apply Subtype.ext
  rw [disk_smul_coe]
  exact mul_zero _

def originStabilizer : MulAction.stabilizer C4 origin ≃* C4 where
  toFun g := g.val
  invFun g := ⟨g, fixed g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem origin_null : quotient {⟦origin⟧} = 0 := by
  have he : (Quotient.mk'' : Disk → MulAction.orbitRel.Quotient C4 Disk) ⁻¹' {⟦origin⟧} =
      {origin} := by
    ext x
    change (⟦x⟧ : MulAction.orbitRel.Quotient C4 Disk) = ⟦origin⟧ ↔ x = origin
    constructor
    · intro h
      obtain ⟨g,rfl⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
      exact fixed g
    · rintro rfl
      rfl
  have hm : MeasurableSet ({⟦origin⟧} : Set (MulAction.orbitRel.Quotient C4 Disk)) :=
    measurableSet_quotient.mpr (by rw [he]; exact measurableSet_singleton _)
  have hz : planar {origin} = 0 := by
    erw [planar, Measure.comap_apply _ Subtype.val_injective
      (MeasurableEmbedding.subtype_coe (show MeasurableSet (disk : Set ℂ) from
        measurableSet_ball)).measurableSet_image' _ (measurableSet_singleton _)]
    simp
  have ha : area {origin} = 0 := withDensity_absolutelyContinuous _ _ hz
  rw [quotient, FiniteQuotient.measure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_quotient_mk'' hm, he, ha, mul_zero]

end Orbifold.QuotientArea
