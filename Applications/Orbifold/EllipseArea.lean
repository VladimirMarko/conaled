import Applications.Orbifold.QuotientArea

/-! Transport of hyperbolic area under the anisotropic stretch of the disk. -/
noncomputable section
namespace Orbifold.EllipseArea
open MeasureTheory Orbifolds.QuarterTurn DiskAtlas SquareKit
open scoped ENNReal

def planar : Measure Ellipse := Measure.comap Subtype.val volume

def factor (y : Ellipse) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / (1 - ((y : ℂ).re / 2)^2 - (y : ℂ).im^2)^2)

def area : Measure Ellipse := planar.withDensity factor

theorem det_stretch : LinearMap.det stretch.toLinearMap = 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  norm_num [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

theorem map_planar : QuotientArea.planar.map diskEllipse = (2 : ℝ≥0∞)⁻¹ • planar := by
  have he := ellipse.isOpen.measurableSet
  have hd := disk.isOpen.measurableSet
  apply (MeasurableEmbedding.subtype_coe he).map_injective
  erw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    Measure.map_map measurable_subtype_coe diskEllipse.continuous.measurable]
  change QuotientArea.planar.map (stretch ∘ Subtype.val) = _
  erw [← Measure.map_map stretch.continuous.measurable measurable_subtype_coe]
  erw [(measurePreserving_subtype_coe (μa := volume) hd).map_eq,
    (measurePreserving_subtype_coe (μa := volume) he).map_eq]
  have hp : stretch ⁻¹' (ellipse : Set ℂ) = disk := by
    ext z
    change stretch.symm (stretch z) ∈ (disk : Set ℂ) ↔ _
    simp
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (show LinearMap.det stretch.toLinearMap ≠ 0 by rw [det_stretch]; norm_num)
  rw [det_stretch] at hm
  rw [← hp, ← Measure.restrict_map stretch.continuous.measurable he]
  erw [hm, Measure.restrict_smul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num

theorem factor_eq (y : Ellipse) :
    factor y = (2 : ℝ≥0∞)⁻¹ * QuotientArea.factor (diskEllipse.symm y) := by
  rw [← ENNReal.ofReal_coe_nnreal, QuotientArea.factor_eq]
  change factor y = _ * ENNReal.ofReal (localDensity false (stretch.symm y))
  rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  unfold factor
  congr 1
  simp [localDensity, scale, DiskConnection.gap, Complex.normSq_apply]
  ring

theorem map_area : QuotientArea.area.map diskEllipse = area := by
  let f (y : Ellipse) : ℝ≥0∞ := QuotientArea.factor (diskEllipse.symm y)
  have hf : Measurable f := QuotientArea.factor_measurable.coe_nnreal_ennreal.comp
    diskEllipse.symm.continuous.measurable
  have he : factor = (2 : ℝ≥0∞)⁻¹ • f := funext factor_eq
  rw [area, he, withDensity_smul _ hf, ← withDensity_smul_measure, ← map_planar]
  have hm := diskEllipse.continuous.measurable
  ext s hs
  erw [Measure.map_apply hm hs, QuotientArea.area, withDensity_apply _ (hm hs),
    withDensity_apply _ hs, setLIntegral_map hs hf hm]
  simp [f]

theorem area_preserving (g : C4) : MeasurePreserving (fun y : Ellipse => g • y) area area := by
  have hm := (ellipse_action_smooth g).continuous.measurable
  refine ⟨hm, ?_⟩
  rw [← map_area]
  have hp := QuotientArea.area_preserving g
  have he : (fun y : Ellipse => g • y) ∘ diskEllipse =
      diskEllipse ∘ (fun x : Disk => g • x) := funext fun x => (diskEllipse_equivariant g x).symm
  erw [Measure.map_map hm diskEllipse.continuous.measurable, he,
    ← Measure.map_map diskEllipse.continuous.measurable hp.measurable, hp.map_eq]

def quotient := FiniteQuotient.measure C4 area

open scoped Manifold
local instance : DiffeologicalSpace Disk := IsManifold.toDiffeology 𝓘(ℝ, ℂ) Disk
local instance : DiffeologicalSpace Ellipse := IsManifold.toDiffeology 𝓘(ℝ, ℂ) Ellipse

def comparison : MulAction.orbitRel.Quotient C4 Disk ≃ᵐ MulAction.orbitRel.Quotient C4 Ellipse where
  toEquiv := quotientComparison.toEquiv
  measurable_toFun := measurable_from_quotient.mpr
    (measurable_quotient_mk''.comp diskEllipse.continuous.measurable)
  measurable_invFun := measurable_from_quotient.mpr
    (measurable_quotient_mk''.comp diskEllipse.symm.continuous.measurable)

theorem comparison_preserving : MeasurePreserving comparison QuotientArea.quotient quotient := by
  refine ⟨comparison.measurable, ?_⟩
  unfold QuotientArea.quotient quotient FiniteQuotient.measure
  rw [Measure.map_smul _ comparison.measurable.aemeasurable,
    Measure.map_map comparison.measurable measurable_quotient_mk'', ← map_area]
  erw [Measure.map_map measurable_quotient_mk'' diskEllipse.continuous.measurable]
  rfl

theorem integral (w : MulAction.orbitRel.Quotient C4 Ellipse → ℝ) :
    (∫ x, w (comparison x) ∂QuotientArea.quotient) = ∫ y, w y ∂quotient :=
  comparison_preserving.integral_comp' w

end Orbifold.EllipseArea
