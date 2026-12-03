import Applications.Matroid.PluckerChartRing
import Examples.MatroidChartOverlap

/-! Integral polynomial presentations, coefficient change, and overlap consumers. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidChartRing
open Applications.Matroid Applications.Matroid.Coefficients PluckerCharts
open MatroidCharts MatroidChartOverlap

/-- The freely varying integral coordinate remains visible through both comparisons. -/
theorem integral_comparison (n : ℤ) :
    (IntegralChart.evaluate (integralPoint n)).comp (IntegralChart.universalRingEquiv .p12).toRingHom =
      UniversalRing.lift (integralMap n) := by
  apply (IntegralChart.universalHomEquiv .p12).injective
  apply Subtype.ext
  funext i
  change IntegralChart.evaluate (integralPoint n) (IntegralChart.fromUniversal .p12
    (UniversalRing.unit (Algebra .p12) (coordinate .p12 i))) =
      UniversalRing.lift (integralMap n) (UniversalRing.unit (Algebra .p12)
        (coordinate .p12 i))
  rw [IntegralChart.fromUniversal_coordinate, IntegralChart.evaluate_coordinate,
    UniversalRing.lift_unit, integralMap_coordinate]
  rfl

/-- Eliminating coordinate 34 recovers the actual rational minor a-1. -/
theorem rational_elimination (a : ℚ) :
    IntegralChart.evaluate (rationalPoint a) (IntegralChart.fourRingEquiv.symm
      (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2)) = a-1 := by
  change IntegralChart.evaluate (rationalPoint a) (IntegralChart.fromFour _) = _
  simp only [map_sub, map_mul, IntegralChart.fromFour_X]
  change IntegralChart.evaluate (rationalPoint a) (IntegralChart.coordinate .p12 .p13) *
      IntegralChart.evaluate (rationalPoint a) (IntegralChart.coordinate .p12 .p24) -
      IntegralChart.evaluate (rationalPoint a) (IntegralChart.coordinate .p12 .p14) *
      IntegralChart.evaluate (rationalPoint a) (IntegralChart.coordinate .p12 .p23) = a - 1
  simp only [IntegralChart.evaluate_coordinate]
  change 1 * (-1 : ℚ) - a * (-1) = a - 1
  ring

/-- The quotient construction admits the trivial ring as a target. -/
theorem trivial_represented :
    IntegralChart.homEquiv .p12 (IntegralChart.evaluate trivialPoint) = trivialPoint :=
  (IntegralChart.homEquiv .p12).apply_symm_apply _

/-- The coordinate two remains nonzero and squares to zero in the target Z/4. -/
theorem nilpotent_coordinate :
    let q := (integralPoint 2).map (Hom.ofRingHom (Int.castRingHom (ZMod 4)))
    IntegralChart.evaluate q (IntegralChart.coordinate .p12 .p13) ≠ 0 ∧
      IntegralChart.evaluate q (IntegralChart.coordinate .p12 .p13) ^ 2 = 0 := by
  dsimp only
  rw [IntegralChart.evaluate_coordinate]
  change (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ^ 2 = 0
  decide

/-- The ring presentation represents the same reciprocal coordinate on a second chart. -/
theorem overlap_reciprocal :
    IntegralChart.evaluate (overlapPointEquiv .p12 .p14 twoPoint).val
      (IntegralChart.coordinate .p14 .p12) =
        (twoMap.comp (transition .p12 .p14)) (overlapCoordinate .p14 .p12 .p12) := by
  rw [transition_two, IntegralChart.evaluate_coordinate]
  change (1 : ℚ) * (↑twoPoint.property.unit⁻¹ : ℚ) = 1/2
  norm_num [twoPoint, rationalPoint, rationalTuple]

/-- Coordinate killing agrees with the public target-naturality theorem. -/
theorem reduction_natural :
    IntegralChart.homEquiv .p12 ((Int.castRingHom (ZMod 2)).comp (IntegralChart.evaluate (integralPoint 2))) =
      (integralPoint 2).map modTwo := by
  rw [IntegralChart.homEquiv_natural]
  exact congrArg (fun q : Chart .p12 ℤ => q.map modTwo)
    ((IntegralChart.homEquiv .p12).apply_symm_apply _)

end Examples.MatroidChartRing
