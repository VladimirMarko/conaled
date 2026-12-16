import Applications.Matroid.PositiveBlueprintLocalization
import Examples.MatroidChartField
import Examples.MatroidChartRing
import Examples.MatroidChartOverlap

/-! # Homogeneous and positive chart consumers

These cases exercise graded nullity, zero divisors, coefficient-killing maps,
the trivial band, distinct scales, and carrier-identifying positive relations.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidHomogeneous
open Applications.Matroid Applications.Matroid.Coefficients PluckerCharts
open MatroidCharts

/-- The coefficientwise construction permits a product of nonzero coefficients to vanish. -/
theorem monomial_product_mod_four (n m : ℤ) :
    LaurentBand.monomial (ZMod 4) 2 n * LaurentBand.monomial (ZMod 4) 2 m = 0 := by
  rw [LaurentBand.monomial_mul]
  have h : (2 : ZMod 4) * 2 = 0 := by decide
  rw [h, LaurentBand.monomial_zero]

/-- Coefficient changes may kill an entire nonzero homogeneous monomial. -/
theorem monomial_killed_mod_two (n : ℤ) :
    LaurentBand.monomial ℤ 2 n ≠ 0 ∧
    LaurentBand.map modTwo (LaurentBand.monomial ℤ 2 n) = 0 := by
  constructor
  · intro h
    have hc := congrArg (LaurentBand.coeff ℤ n) h
    norm_num only [LaurentBand.coeff_monomial, ite_true, LaurentBand.coeff_zero] at hc
  · rw [LaurentBand.map_monomial]
    have h : modTwo 2 = 0 := by
      change (2 : ZMod 2) = 0
      decide
    rw [h, LaurentBand.monomial_zero]

/-- Identifying zero across all Laurent degrees also handles trivial coefficient bands. -/
example : Subsingleton (LaurentBand.Carrier (ZMod 1)) := inferInstance

open FusionCounterexample in
/-- Taking Laurent monomials does not add the separating fusion relation. -/
theorem fusion_monomial_not_null (n : ℤ) : ¬ IsNull ((positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0).map
    (fun a => LaurentBand.monomial _ a n)) := by
  rw [LaurentBand.null_monomial_iff]
  exact four_not_null

/-- Every chart's degree-zero coordinate is the actual localized ratio. -/
example (j i : Coordinate) :
    (PluckerHomogeneous.degreeZeroEquiv j (coordinate j i)).val =
      PluckerHomogeneous.localCoordinate j i * (↑(PluckerHomogeneous.scale j)⁻¹ : PluckerHomogeneous.Localized j) :=
  PluckerHomogeneous.degreeZeroEquiv_coordinate j i

/-- Null sums in a chart are reflected by their degree-zero realization. -/
example (j : Coordinate) (s : Multiset (Algebra j)) :
    IsNull (s.map (PluckerHomogeneous.degreeZeroEquiv j)) ↔ IsNull s :=
  PluckerHomogeneous.degreeZero_null_iff j s

def loopRational : Chart .p12 ℚ := (integralPoint 0).map (Hom.ofRingHom (Int.castRingHom ℚ))
def twoUnit : ℚˣ := Units.mk0 2 (by norm_num)
def loopScale (u : ℚˣ) : Hom (PluckerHomogeneous.Localized .p12) ℚ :=
  (PluckerHomogeneous.localizedHomEquiv .p12).symm (loopRational,u)

/-- Scales one and two retain the same loop point and give different full-localization maps. -/
theorem loop_scales_distinct : loopScale 1 ≠ loopScale twoUnit := by
  apply PluckerHomogeneous.scales_separate
  intro h
  have he := congrArg Units.val h
  norm_num [twoUnit] at he

theorem loop_scales_same_normalization (u : ℚˣ) :
    (PluckerHomogeneous.localizedHomEquiv .p12 (loopScale u)).1 = loopRational := by
  exact congrArg Prod.fst ((PluckerHomogeneous.localizedHomEquiv .p12).apply_symm_apply (loopRational,u))

/-- The selected homogeneous coordinate observes the retained scale. -/
example : loopScale twoUnit (PluckerHomogeneous.localCoordinate .p12 .p12) = 2 := by
  rw [loopScale, PluckerHomogeneous.localizedHomEquiv_symm_coordinate, loopRational.property.1]
  simp [twoUnit]

/-- Trivial targets still satisfy the full localization representation. -/
example : PluckerHomogeneous.localizedHomEquiv .p12
    ((PluckerHomogeneous.localizedHomEquiv .p12).symm (trivialPoint,1)) = (trivialPoint,1) :=
  (PluckerHomogeneous.localizedHomEquiv .p12).apply_symm_apply _

/-- The independent positive presentation also imposes genuine carrier equalities. -/
def positiveSupport : Hom (Algebra .p12) (PositivePresentation.Carrier supportRelation) :=
  PositivePresentation.projection supportRelation

theorem positiveSupport_zero : positiveSupport (coordinate .p12 .p34) = 0 := by
  apply (Band.null_singleton_iff _).mp
  exact PositivePresentation.Generated.relation (R := supportRelation) (s := {coordinate .p12 .p34}) rfl

theorem positiveSupport_identifies :
    positiveSupport (coordinate .p12 .p13) * positiveSupport (coordinate .p12 .p24) =
      positiveSupport (coordinate .p12 .p14) * positiveSupport (coordinate .p12 .p23) :=
  support_equation positiveSupport positiveSupport_zero

/-- Positive chart coefficients retain integral nonunits before reduction modulo two. -/
def positiveIntegral (n : ℤ) : Hom (PositivePluckerCharts.Algebra .p12) ℤ :=
  (PositivePluckerCharts.bandHomEquiv .p12).symm (integralPoint n)
example : positiveIntegral 2 (PositivePluckerCharts.coordinate .p12 .p13) = 2 :=
  PositivePluckerCharts.bandHomEquiv_symm_coordinate _ _ _
example : (modTwo.comp (positiveIntegral 2)) (PositivePluckerCharts.coordinate .p12 .p13) = 0 := by
  rw [Hom.comp_apply, positiveIntegral, PositivePluckerCharts.bandHomEquiv_symm_coordinate]
  change (2 : ZMod 2) = 0
  decide

/-- The native ordered-blue universal property applies to a trivial target as well. -/
example : Nonempty (OrderedBlueprint.Hom (PositivePluckerCharts.ordered .p12) (OrderedBlueprint.positive (ZMod 1))) :=
  ⟨(PositivePluckerCharts.homEquiv (OrderedBlueprint.positive (ZMod 1)) .p12).symm
    (trivialPoint.map (OrderedBlueprint.embedRecovered (ZMod 1)))⟩

/-- Rational parameters remain distinct after passing through actual degree-zero charts. -/
def degreeZeroRational (a : ℚ) : Hom (PluckerHomogeneous.DegreeZero .p12) ℚ :=
  ((homEquiv .p12).symm (rationalPoint a)).comp (PluckerHomogeneous.fromDegreeZero .p12)

theorem degreeZero_rational_coordinates (a : ℚ) :
    homEquiv .p12 ((degreeZeroRational a).comp (PluckerHomogeneous.toDegreeZero .p12)) = rationalPoint a := by
  apply Subtype.ext
  funext i
  simp only [homEquiv_apply, Hom.comp_apply, degreeZeroRational,
    PluckerHomogeneous.fromDegreeZero_toDegreeZero, homEquiv_symm_coordinate]

theorem degreeZero_rational_field (a : ℚ) :
    FieldChart.coordinates (homEquiv .p12 ((degreeZeroRational a).comp (PluckerHomogeneous.toDegreeZero .p12))) =
      MatroidCoefficients.fourCoordinates a := by
  rw [degreeZero_rational_coordinates]
  exact MatroidChartField.rational_alternating a

theorem degreeZero_rational_distinct : degreeZeroRational 2 ≠ degreeZeroRational 3 := by
  intro h
  have he := congrArg (fun f : Hom (PluckerHomogeneous.DegreeZero .p12) ℚ =>
    FieldChart.coordinates (homEquiv .p12 (f.comp (PluckerHomogeneous.toDegreeZero .p12)))) h
  rw [degreeZero_rational_coordinates, degreeZero_rational_coordinates] at he
  exact MatroidChartField.rational_distinct he

/-- The positive overlap comparison connects to the retained nontrivial unit ratio. -/
example :
    ((MatroidChartOverlap.twoMap.comp (transition .p12 .p14)).comp
      (PositivePluckerCharts.overlapToBand .p14 .p12))
        (PositivePluckerCharts.overlapCoordinate .p14 .p12 .p12) = 1/2 := by
  rw [Hom.comp_apply, PositivePluckerCharts.overlapToBand_coordinate]
  exact MatroidChartOverlap.transition_two

/-- A noncancellative target is admitted by the independent positive overlap lift. -/
example : PositivePluckerCharts.overlapBandHomEquiv .p12 .p13
    ((PositivePluckerCharts.overlapBandHomEquiv .p12 .p13).symm MatroidChartOverlap.modFourPoint) =
      MatroidChartOverlap.modFourPoint :=
  (PositivePluckerCharts.overlapBandHomEquiv .p12 .p13).apply_symm_apply _

/-- The positive localization at zero also has a one-element coefficient carrier. -/
example : Subsingleton (PositiveLocalization.ordered (Submonoid.powers (0 : ℤ))).Coeff :=
  MatroidCharts.zero_localization

/-- The independent homogeneous positive localization has exactly the prior degree-zero coefficients. -/
example (j : Coordinate) (x : (PositivePluckerHomogeneous.localizedOrdered j).Coeff) :
    (∃ a : PluckerHomogeneous.DegreeZero j, (PositivePluckerHomogeneous.degreeZeroEmbedding j).coeff a = x) ↔
      PluckerHomogeneous.IsLocalizedHomogeneous j 0 (PositivePluckerHomogeneous.localizedToBand j x) :=
  PositivePluckerHomogeneous.degreeZero_image_iff j x

/-- Independent positive order and integral chart rings agree on every coordinate generator. -/
example (j i : Coordinate) :
    PositivePluckerHomogeneous.chartRingEquiv j (OrderedBlueprint.RingExtension.unitCoeff _
      (PositivePluckerCharts.coordinate j i)) = IntegralChart.coordinate j i :=
  PositivePluckerHomogeneous.chartRingEquiv_coordinate j i

end Examples.MatroidHomogeneous
