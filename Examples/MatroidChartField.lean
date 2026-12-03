import Applications.Matroid.PluckerChartField
import Examples.MatroidCharts

/-! Alternating-coordinate recovery from normalized chart points. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidChartField
open Applications.Matroid Applications.Matroid.Coefficients PluckerCharts
open MatroidCharts

/-- Every ordered minor, including repetitions and reversals, recovers the original family. -/
theorem rational_alternating (a : ℚ) :
    FieldChart.coordinates (rationalPoint a) = MatroidCoefficients.fourCoordinates a := by
  ext x
  have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = i, x 1 = j
  fin_cases i <;> fin_cases j <;>
    simp [FieldChart.coordinates, FieldChart.ordered, rationalPoint, rationalTuple,
      MatroidCoefficients.fourCoordinates, FieldPlucker.rankTwo,
      FieldPlucker.minorTwo, MatroidCoefficients.fourColumns]

/-- The new alternating adapter distinguishes the two retained rational parameters. -/
theorem rational_distinct :
    FieldChart.coordinates (rationalPoint 2) ≠ FieldChart.coordinates (rationalPoint 3) := by
  intro h
  have he := congrArg (fun p : PluckerCoordinates ℚ (Fin 4) 2 => p (FieldChart.pair .p14)) h
  simp only [FieldChart.coordinates_pair] at he
  norm_num [rationalPoint, rationalTuple] at he


/-- The strong inverse returns the independently specified rational chart point. -/
theorem rational_inverse (a : ℚ) :
    (FieldChart.normalizedEquiv .p12).symm
      ⟨MatroidCoefficients.fourCoordinates a, MatroidCoefficients.four_strong a, by
        norm_num [FieldChart.pair, MatroidCoefficients.fourCoordinates,
          FieldPlucker.rankTwo, FieldPlucker.minorTwo, MatroidCoefficients.fourColumns]⟩ =
      rationalPoint a := by
  apply Subtype.ext
  funext i
  change MatroidCoefficients.fourCoordinates a (FieldChart.pair i) = (rationalPoint a).val i
  rw [← rational_alternating]
  exact FieldChart.coordinates_pair _ _

/-- Faithful normalized recovery also distinguishes the recovered subspaces. -/
theorem rational_subspaces_distinct :
    FieldChart.subspace (rationalPoint 2) ≠ FieldChart.subspace (rationalPoint 3) := by
  intro h
  exact rational_distinct (congrArg FieldChart.coordinates ((FieldChart.subspace_injective .p12) h))

/-- The chart permits a single nonzero pair and the corresponding loop coordinates. -/
def loopPoint : Chart .p12 ℚ :=
  ⟨fun i => if i = .p12 then 1 else 0, by decide, by simp [quadric, IsNull]⟩

theorem loop_strong_and_zero :
    (FieldChart.coordinates loopPoint).Strong ∧
      FieldChart.coordinates loopPoint (FieldChart.pair .p34) = 0 := by
  exact ⟨FieldChart.coordinates_strong _, by rw [FieldChart.coordinates_pair]; rfl⟩

/-- In characteristic two, reversed nonzero coordinates agree but repetitions still vanish. -/
def charTwoPoint : Chart .p12 (ZMod 2) :=
  ⟨fun i => if i = .p24 then 0 else 1, by decide, by
    simp [quadric, IsNull, ring_negative]
    decide⟩

theorem charTwo_alternation :
    (FieldChart.coordinates charTwoPoint).Strong ∧
    FieldChart.coordinates charTwoPoint ![1,0] = 1 ∧
    FieldChart.coordinates charTwoPoint ![0,0] = 0 := by
  refine ⟨FieldChart.coordinates_strong _, ?_, ?_⟩
  · change Tract.epsilon * (1 : ZMod 2) = 1
    rw [field_epsilon]
    decide
  · exact FieldChart.pair_self _ _

/-- The comparison applies to Krasner, retaining its genuine three-term null sum. -/
def krasnerPoint : Chart .p12 Krasner := (rationalPoint 2).map (Krasner.support ℚ)

theorem krasner_natural :
    FieldChart.normalizedEquiv .p12 krasnerPoint =
      (FieldChart.normalizedEquiv .p12 (rationalPoint 2)).map (Krasner.support ℚ) :=
  FieldChart.normalizedEquiv_natural _ _ _

theorem krasner_three_nonzero :
    krasnerPoint.val .p12 * krasnerPoint.val .p34 = 1 ∧
    krasnerPoint.val .p13 * krasnerPoint.val .p24 = 1 ∧
    krasnerPoint.val .p14 * krasnerPoint.val .p23 = 1 := by
  dsimp only [krasnerPoint]
  simp only [Chart.map_apply]
  norm_num [rationalPoint, rationalTuple, Krasner.support_apply, Krasner.supportMap]

/-- Coefficient extension reaches the same actual row subspace via either public route. -/
theorem rational_real_subspace (a : ℚ) :
    FieldChart.subspace ((rationalPoint a).map (Hom.ofRingHom (algebraMap ℚ ℝ))) =
      FieldPlucker.scalarExtend (algebraMap ℚ ℝ) (FieldChart.subspace (rationalPoint a)) :=
  FieldChart.subspace_map _ _

/-- The native Grassmannian keeps that row submodule with quotient rank two. -/
theorem rational_grassmannian (a : ℚ) :
    (FieldChart.grassmannian (rationalPoint a)).toSubmodule =
      (FieldChart.subspace (rationalPoint a)).val := FieldChart.grassmannian_submodule _


/-- Krasner coefficient change still forgets the rational parameter. -/
theorem krasner_erasure :
    (rationalPoint 2).map (Krasner.support ℚ) = (rationalPoint 3).map (Krasner.support ℚ) := by
  apply (FieldChart.normalizedEquiv .p12).injective
  apply Subtype.ext
  change FieldChart.coordinates ((rationalPoint 2).map (Krasner.support ℚ)) =
    FieldChart.coordinates ((rationalPoint 3).map (Krasner.support ℚ))
  rw [FieldChart.coordinates_map, FieldChart.coordinates_map,
    rational_alternating, rational_alternating]
  exact MatroidCoefficients.rational_support_erasure

end Examples.MatroidChartField
