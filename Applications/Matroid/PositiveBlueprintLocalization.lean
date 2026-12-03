import Applications.Matroid.PositiveBlueprintPresentation
import Applications.Matroid.PluckerChartRing

/-! # Positive localization and homogeneous degree-zero comparison

The free ambient order uses actual common-denominator null witnesses. This
construction applies to the independently generated positive presentation and
compares with localization of the descended band, including zero denominators.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.PositiveLocalization
universe u v w z t
variable {A : Type u} [CommMonoidWithZero A] [NullRelation A] [Band A]
variable (S : Submonoid A)

/-- Free sums over multiplicative fractions, ordered by common-denominator null increments. -/
def ordered : OrderedBlueprint.{u,u} where
  Coeff := BandLocalization.Carrier S
  Ambient := PointedMonoidSemiring.Free (BandLocalization.Carrier S)
  ι := PointedMonoidSemiring.generator _
  injective := PointedMonoidSemiring.generator_injective _
  generates := PointedMonoidSemiring.exists_multiset _
  order := PositiveBlueprint.partialOrder
  add_mono := by
    rintro a b ⟨n,hn,rfl⟩ c
    exact ⟨n,hn,by ac_rfl⟩
  mul_mono := by
    rintro a b ⟨n,hn,rfl⟩ c
    exact ⟨c*n,PositiveBlueprint.null_mul c hn,mul_add c a n⟩
instance : OrderedBlueprint.UniqueWeakInverses (ordered S) :=
  OrderedBlueprint.positive_uniqueWeakInverses _

theorem order_null_iff (s : Multiset (BandLocalization.Carrier S)) :
    @LE.le (ordered S).Ambient (ordered S).order.toLE 0 (PointedMonoidSemiring.ofMultiset _ s) ↔
      ∃ d : S, ∃ t : Multiset A, IsNull t ∧ BandLocalization.Numerators S d s t :=
  OrderedBlueprint.positive_null_iff s

variable (T : OrderedBlueprint.{v,w}) [OrderedBlueprint.UniqueWeakInverses T]
/-- The native ordered-blue universal property inverts exactly the prescribed denominators. -/
def homEquiv : OrderedBlueprint.Hom (ordered S) T ≃
    {f : Hom A (OrderedBlueprint.Extracted T) // ∀ s : S, IsUnit (f s)} :=
  OrderedBlueprint.homEquiv.trans (BandLocalization.homEquiv S)

@[simp] theorem homEquiv_unit (f : OrderedBlueprint.Hom (ordered S) T) (a : A) :
    ((homEquiv S T f).val a).val = f.coeff (BandLocalization.of S a) := rfl

def nativeHomEquiv : OrderedBlueprint.Hom (ordered S) T ≃
    {f : OrderedBlueprint.Hom (OrderedBlueprint.positive A) T // ∀ s : S, IsUnit (f.coeff (s : A))} :=
  (homEquiv S T).trans
    { toFun := fun f => ⟨OrderedBlueprint.extend f.val, fun s =>
        (MulEquiv.isUnit_map (OrderedBlueprint.extractMulEquiv T)).mpr (f.property s)⟩
      invFun := fun f => ⟨OrderedBlueprint.restrict f.val, fun s =>
        (MulEquiv.isUnit_map (OrderedBlueprint.extractMulEquiv T)).mp (f.property s)⟩
      left_inv := fun f => by apply Subtype.ext; exact OrderedBlueprint.restrict_extend f.val
      right_inv := fun f => by apply Subtype.ext; exact OrderedBlueprint.extend_restrict f.val }

variable {U : OrderedBlueprint.{z,t}} [OrderedBlueprint.UniqueWeakInverses U]
theorem homEquiv_natural (f : OrderedBlueprint.Hom (ordered S) T) (g : OrderedBlueprint.Hom T U) :
    (homEquiv S U (g.comp f)).val = (OrderedBlueprint.extractMap g).comp (homEquiv S T f).val := rfl

end Applications.Matroid.Coefficients.PositiveLocalization

namespace Applications.Matroid.Coefficients.PositivePresentation
universe u
variable {A : Type u} [CommMonoidWithZero A] [NullRelation A] [Band A]
variable (R : Multiset A → Prop) (S : Submonoid (Carrier R))

/-- The old descended-null localization, kept distinct from the independent source order. -/
def BandLocalized := BandLocalization.Carrier (B := (NullIdeal.generated R).Quotient) S
instance : CommMonoidWithZero (BandLocalized R S) :=
  inferInstanceAs (CommMonoidWithZero (BandLocalization.Carrier (B := (NullIdeal.generated R).Quotient) S))
instance : NullRelation (BandLocalized R S) :=
  inferInstanceAs (NullRelation (BandLocalization.Carrier (B := (NullIdeal.generated R).Quotient) S))
instance : Band (BandLocalized R S) :=
  inferInstanceAs (Band (BandLocalization.Carrier (B := (NullIdeal.generated R).Quotient) S))

def bandLocalizedUnit : Hom (NullIdeal.generated R).Quotient (BandLocalized R S) :=
  BandLocalization.unit (B := (NullIdeal.generated R).Quotient) S

/-- Comparison extends through actual localization maps and retains all numerator witnesses. -/
def localizationToBand : Hom (BandLocalization.Carrier S) (BandLocalized R S) :=
  BandLocalization.lift S ((bandLocalizedUnit R S).comp (toBand R)) (by
    intro s
    exact (Localization.monoidOf S).map_units s)
def localizationFromBand : Hom (BandLocalized R S) (BandLocalization.Carrier S) :=
  BandLocalization.lift (B := (NullIdeal.generated R).Quotient) S ((BandLocalization.unit S).comp (fromBand R)) (by
    intro s
    exact (Localization.monoidOf S).map_units s)

@[simp] theorem localizationToBand_of (a : Carrier R) :
    localizationToBand R S (BandLocalization.of S a) = bandLocalizedUnit R S (toBand R a) :=
  BandLocalization.lift_of _ _ _ _
@[simp] theorem localizationFromBand_of (a : (NullIdeal.generated R).Quotient) :
    localizationFromBand R S (bandLocalizedUnit R S a) = BandLocalization.of S (fromBand R a) :=
  BandLocalization.lift_of _ _ _ _

theorem localization_from_to : (localizationFromBand R S).comp (localizationToBand R S) = Hom.id _ := by
  apply Hom.ext
  have he : ((localizationFromBand R S).comp (localizationToBand R S)).toMonoidWithZeroHom =
      (Hom.id (BandLocalization.Carrier S)).toMonoidWithZeroHom := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    change localizationFromBand R S (localizationToBand R S (BandLocalization.of S a)) = BandLocalization.of S a
    rw [localizationToBand_of, localizationFromBand_of, fromBand_toBand]
  exact DFunLike.congr_fun he
theorem localization_to_from : (localizationToBand R S).comp (localizationFromBand R S) = Hom.id _ := by
  apply Hom.ext
  have he : ((localizationToBand R S).comp (localizationFromBand R S)).toMonoidWithZeroHom =
      (Hom.id (BandLocalized R S)).toMonoidWithZeroHom := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    change localizationToBand R S (localizationFromBand R S (bandLocalizedUnit R S a)) = bandLocalizedUnit R S a
    rw [localizationFromBand_of, localizationToBand_of, toBand_fromBand]
  exact DFunLike.congr_fun he

def localizedToPositive : OrderedBlueprint.Hom (PositiveLocalization.ordered S)
    (OrderedBlueprint.positive (BandLocalized R S)) := OrderedBlueprint.positiveMap (localizationToBand R S)
def localizedFromPositive : OrderedBlueprint.Hom (OrderedBlueprint.positive (BandLocalized R S))
    (PositiveLocalization.ordered S) := OrderedBlueprint.positiveMap (localizationFromBand R S)

theorem localized_to_from_positive :
    (localizedToPositive R S).comp (localizedFromPositive R S) = OrderedBlueprint.Hom.id _ := by
  rw [localizedToPositive, localizedFromPositive, ← OrderedBlueprint.positiveMap_comp, localization_to_from]
  apply OrderedBlueprint.Hom.ext
  rfl
theorem localized_from_to_positive :
    (localizedFromPositive R S).comp (localizedToPositive R S) = OrderedBlueprint.Hom.id _ := by
  rw [localizedToPositive, localizedFromPositive, ← OrderedBlueprint.positiveMap_comp, localization_from_to]
  apply OrderedBlueprint.Hom.ext
  rfl

/-- The comparison reflects order, not just extracted null equations. -/
theorem localized_order_iff (x y : (PositiveLocalization.ordered S).Ambient) :
    (localizedToPositive R S).ambient x ≤ (localizedToPositive R S).ambient y ↔ x ≤ y := by
  constructor
  · intro h
    have he := (localizedFromPositive R S).monotone h
    have hi := localized_from_to_positive R S
    have hx := congrArg (fun f : OrderedBlueprint.Hom (PositiveLocalization.ordered S)
      (PositiveLocalization.ordered S) => f.ambient x) hi
    have hy := congrArg (fun f : OrderedBlueprint.Hom (PositiveLocalization.ordered S)
      (PositiveLocalization.ordered S) => f.ambient y) hi
    change (localizedFromPositive R S).ambient ((localizedToPositive R S).ambient x) = x at hx
    change (localizedFromPositive R S).ambient ((localizedToPositive R S).ambient y) = y at hy
    rw [hx,hy] at he
    exact he
  · intro h; exact (localizedToPositive R S).monotone h

/-- The independently constructed blueprint ring extends the localized band ring. -/
def localizedRingEquiv : OrderedBlueprint.RingExtension.Extension (PositiveLocalization.ordered S) ≃+*
    UniversalRing.Extension (BandLocalized R S) :=
  (RingEquiv.ofRingHom (OrderedBlueprint.RingExtension.map (localizedToPositive R S))
    (OrderedBlueprint.RingExtension.map (localizedFromPositive R S)) (by
      rw [← OrderedBlueprint.RingExtension.map_comp, localized_to_from_positive, OrderedBlueprint.RingExtension.map_id]) (by
      rw [← OrderedBlueprint.RingExtension.map_comp, localized_from_to_positive, OrderedBlueprint.RingExtension.map_id])).trans
    (OrderedBlueprint.RingExtension.positiveRingEquiv _)

@[simp] theorem localizedRingEquiv_of (a : Carrier R) :
    localizedRingEquiv R S (OrderedBlueprint.RingExtension.unitCoeff _ (BandLocalization.of S a)) =
      UniversalRing.unit (BandLocalized R S) (bandLocalizedUnit R S (toBand R a)) := by
  change OrderedBlueprint.RingExtension.positiveRingEquiv _
    (OrderedBlueprint.RingExtension.map (localizedToPositive R S)
      (OrderedBlueprint.RingExtension.unitCoeff _ (BandLocalization.of S a))) = _
  rw [OrderedBlueprint.RingExtension.map_unit, OrderedBlueprint.RingExtension.positiveRingEquiv_unit]
  exact congrArg (UniversalRing.unit _) (localizationToBand_of R S a)

/-- Blueprint ring extension commutes with localization after the null equations are imposed. -/
def ringLocalizationEquiv : OrderedBlueprint.RingExtension.Extension (PositiveLocalization.ordered S) ≃+*
    BandLocalization.RingLocalization (B := (NullIdeal.generated R).Quotient) S :=
  (localizedRingEquiv R S).trans (BandLocalization.ringEquiv (B := (NullIdeal.generated R).Quotient) S)

@[simp] theorem ringLocalizationEquiv_of (a : Carrier R) :
    ringLocalizationEquiv R S (OrderedBlueprint.RingExtension.unitCoeff _ (BandLocalization.of S a)) =
      BandLocalization.toRingLocalization (B := (NullIdeal.generated R).Quotient) S (toBand R a) := by
  change BandLocalization.ringEquiv (B := (NullIdeal.generated R).Quotient) S
    (localizedRingEquiv R S (OrderedBlueprint.RingExtension.unitCoeff _ (BandLocalization.of S a))) = _
  rw [localizedRingEquiv_of]
  exact BandLocalization.extensionToLocalization_unit_of (B := (NullIdeal.generated R).Quotient) S (toBand R a)

end Applications.Matroid.Coefficients.PositivePresentation

namespace Applications.Matroid.PositivePluckerHomogeneous
open Coefficients PluckerCharts
abbrev Algebra := PositivePresentation.Carrier PluckerHomogeneous.relations
def coordinate (i : Coordinate) : Algebra :=
  PositivePresentation.projectionMonoid PluckerHomogeneous.relations (FreeBand.generator Coordinate i)
abbrev ordered := PositivePresentation.ordered PluckerHomogeneous.relations
def denominators (j : Coordinate) : Submonoid Algebra := Submonoid.powers (coordinate j)
abbrev localizedOrdered (j : Coordinate) := PositiveLocalization.ordered (denominators j)

def localizedToBand (j : Coordinate) : Hom (BandLocalization.Carrier (denominators j)) (PluckerHomogeneous.Localized j) :=
  PositivePresentation.localizationToBand PluckerHomogeneous.relations (denominators j)
def localizedFromBand (j : Coordinate) : Hom (PluckerHomogeneous.Localized j) (BandLocalization.Carrier (denominators j)) :=
  PositivePresentation.localizationFromBand PluckerHomogeneous.relations (denominators j)

@[simp] theorem localizedToBand_coordinate (j i : Coordinate) :
    localizedToBand j (BandLocalization.of (denominators j) (coordinate i)) = PluckerHomogeneous.localCoordinate j i :=
  PositivePresentation.localizationToBand_of _ _ _
@[simp] theorem localizedFromBand_coordinate (j i : Coordinate) :
    localizedFromBand j (PluckerHomogeneous.localCoordinate j i) = BandLocalization.of (denominators j) (coordinate i) :=
  PositivePresentation.localizationFromBand_of _ _ _

def localizedToPositive (j : Coordinate) : OrderedBlueprint.Hom (localizedOrdered j)
    (OrderedBlueprint.positive (PluckerHomogeneous.Localized j)) :=
  PositivePresentation.localizedToPositive PluckerHomogeneous.relations (denominators j)
def localizedFromPositive (j : Coordinate) : OrderedBlueprint.Hom
    (OrderedBlueprint.positive (PluckerHomogeneous.Localized j)) (localizedOrdered j) :=
  PositivePresentation.localizedFromPositive PluckerHomogeneous.relations (denominators j)

/-- The independent positive localization reflects the descended homogeneous localization order. -/
theorem localized_order_iff (j : Coordinate) (x y : (localizedOrdered j).Ambient) :
    (localizedToPositive j).ambient x ≤ (localizedToPositive j).ambient y ↔ x ≤ y :=
  PositivePresentation.localized_order_iff _ _ x y

/-- The positive degree-zero object embeds into the independent homogeneous localization. -/
def degreeZeroEmbedding (j : Coordinate) : OrderedBlueprint.Hom
    (OrderedBlueprint.positive (PluckerHomogeneous.DegreeZero j)) (localizedOrdered j) :=
  (localizedFromPositive j).comp (OrderedBlueprint.positiveMap (PluckerHomogeneous.degreeZeroInclusion j))

/-- Its coefficient image is specified by the prior coaction grading, not by chart normalization. -/
theorem degreeZero_image_iff (j : Coordinate) (x : (localizedOrdered j).Coeff) :
    (∃ a : PluckerHomogeneous.DegreeZero j, (degreeZeroEmbedding j).coeff a = x) ↔
      PluckerHomogeneous.IsLocalizedHomogeneous j 0 (localizedToBand j x) := by
  have hto (a : PluckerHomogeneous.Localized j) : localizedToBand j (localizedFromBand j a) = a :=
    congrArg (fun f : Hom (PluckerHomogeneous.Localized j) (PluckerHomogeneous.Localized j) => f a)
      (PositivePresentation.localization_to_from PluckerHomogeneous.relations (denominators j))
  have hfrom (a : (localizedOrdered j).Coeff) : localizedFromBand j (localizedToBand j a) = a :=
    congrArg (fun f : Hom (BandLocalization.Carrier (denominators j)) (BandLocalization.Carrier (denominators j)) => f a)
      (PositivePresentation.localization_from_to PluckerHomogeneous.relations (denominators j))
  constructor
  · rintro ⟨a,rfl⟩
    change PluckerHomogeneous.IsLocalizedHomogeneous j 0 (localizedToBand j (localizedFromBand j a.val))
    rw [hto]
    exact a.property
  · intro h
    refine ⟨⟨localizedToBand j x,h⟩, ?_⟩
    exact hfrom x

/-- The independent positive normalized chart identifies with that degree-zero object. -/
def chartToDegreeZero (j : Coordinate) : OrderedBlueprint.Hom (PositivePluckerCharts.ordered j)
    (OrderedBlueprint.positive (PluckerHomogeneous.DegreeZero j)) :=
  (OrderedBlueprint.positiveMap (PluckerHomogeneous.toDegreeZero j)).comp
    (PositivePresentation.toPositive (relations j))
def degreeZeroToChart (j : Coordinate) : OrderedBlueprint.Hom
    (OrderedBlueprint.positive (PluckerHomogeneous.DegreeZero j)) (PositivePluckerCharts.ordered j) :=
  (PositivePresentation.fromPositive (relations j)).comp
    (OrderedBlueprint.positiveMap (PluckerHomogeneous.fromDegreeZero j))

theorem chart_degreeZero_inverse (j : Coordinate) :
    (degreeZeroToChart j).comp (chartToDegreeZero j) = OrderedBlueprint.Hom.id _ := by
  apply OrderedBlueprint.Hom.ext
  apply MonoidWithZeroHom.ext
  intro a
  exact PluckerHomogeneous.fromDegreeZero_toDegreeZero j a

theorem degreeZero_chart_inverse (j : Coordinate) :
    (chartToDegreeZero j).comp (degreeZeroToChart j) = OrderedBlueprint.Hom.id _ := by
  apply OrderedBlueprint.Hom.ext
  apply MonoidWithZeroHom.ext
  intro a
  exact PluckerHomogeneous.toDegreeZero_fromDegreeZero j a

/-- The positive comparison has the same ratio formula on every one of the six charts. -/
theorem chartToDegreeZero_coordinate (j i : Coordinate) :
    ((chartToDegreeZero j).coeff (PositivePluckerCharts.coordinate j i)).val =
      PluckerHomogeneous.localCoordinate j i *
        (↑(PluckerHomogeneous.scale j)⁻¹ : PluckerHomogeneous.Localized j) :=
  PluckerHomogeneous.degreeZeroEquiv_coordinate j i

/-- Native blueprint ring extension agrees on the actual homogeneous localized generators. -/
def localizedRingEquiv (j : Coordinate) : OrderedBlueprint.RingExtension.Extension (localizedOrdered j) ≃+*
    UniversalRing.Extension (PluckerHomogeneous.Localized j) :=
  PositivePresentation.localizedRingEquiv PluckerHomogeneous.relations (denominators j)
@[simp] theorem localizedRingEquiv_coordinate (j i : Coordinate) :
    localizedRingEquiv j (OrderedBlueprint.RingExtension.unitCoeff _
      (BandLocalization.of (denominators j) (coordinate i))) =
      UniversalRing.unit _ (PluckerHomogeneous.localCoordinate j i) :=
  PositivePresentation.localizedRingEquiv_of _ _ _

/-- Three independently defined routes agree: positive order, band null equations, integral quadric. -/
def chartRingEquiv (j : Coordinate) : OrderedBlueprint.RingExtension.Extension (PositivePluckerCharts.ordered j) ≃+*
    IntegralChart.Carrier j :=
  (PositivePresentation.ringEquiv (relations j)).trans (IntegralChart.universalRingEquiv j)
@[simp] theorem chartRingEquiv_coordinate (j i : Coordinate) :
    chartRingEquiv j (OrderedBlueprint.RingExtension.unitCoeff _ (PositivePluckerCharts.coordinate j i)) =
      IntegralChart.coordinate j i := by
  change IntegralChart.universalRingEquiv j (PositivePresentation.ringEquiv (relations j)
    (OrderedBlueprint.RingExtension.unitCoeff _ (PositivePresentation.projectionMonoid (relations j)
      (FreeBand.generator Coordinate i)))) = _
  rw [PositivePresentation.ringEquiv_generator]
  exact IntegralChart.fromUniversal_coordinate j i

def chart12FourRingEquiv : OrderedBlueprint.RingExtension.Extension (PositivePluckerCharts.ordered .p12) ≃+*
    MvPolynomial (Fin 4) ℤ := (chartRingEquiv .p12).trans IntegralChart.fourRingEquiv

end Applications.Matroid.PositivePluckerHomogeneous
