import Applications.Geometry.PointedMonoidProjectiveLine
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Applications.Geometry.PluckerBandFamilies
/-! # Signed band projective line

The two signed free-band affine charts meet along the actual localization of
the coordinate. False is the zero chart; true is the infinity chart, attached
through coordinate inversion. All overlap maps preserve the constructed band
nullity, including repeated-chart cocycle laws.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open Applications.Matroid.Coefficients BandScalarSheaf BandLine
open Applications.Matroid.PluckerCharts PluckerBandFamilies
namespace BandProjectiveLine
abbrev Affine : Type := FreeBand.Carrier PUnit
def coordinate : Affine := FreeBand.generator PUnit PUnit.unit
abbrev Laurent := BandLocalization.Carrier (Submonoid.powers coordinate)
def inclusion : Applications.Matroid.Coefficients.Hom Affine Laurent :=
  BandLocalization.unit (Submonoid.powers coordinate)
def coordinateUnit : Laurentˣ :=
  ((Localization.monoidOf (Submonoid.powers coordinate)).map_units
    ⟨coordinate, Submonoid.mem_powers coordinate⟩).unit
theorem coordinateUnit_val : (coordinateUnit : Laurent) = inclusion coordinate :=
  IsUnit.unit_spec _
def inverseCoordinate : Applications.Matroid.Coefficients.Hom Affine Laurent :=
  FreeBand.evaluate (fun _ => (coordinateUnit⁻¹ : Laurentˣ))
theorem inverseCoordinate_coordinate : inverseCoordinate coordinate = (coordinateUnit⁻¹ : Laurentˣ) :=
  FreeBand.evaluate_generator _ _
def inversion : Applications.Matroid.Coefficients.Hom Laurent Laurent :=
  BandLocalization.lift (Submonoid.powers coordinate) inverseCoordinate (by
    rintro ⟨a, ⟨n, rfl⟩⟩
    rw [map_pow, inverseCoordinate_coordinate]
    exact coordinateUnit⁻¹.isUnit.pow n)
theorem inversion_coordinate : inversion (inclusion coordinate) = (coordinateUnit⁻¹ : Laurentˣ) := by
  change inversion (BandLocalization.of (Submonoid.powers coordinate) coordinate) = _
  rw [inversion, BandLocalization.lift_of, inverseCoordinate_coordinate]
end BandProjectiveLine
namespace BandProjectiveLine
theorem inversion_coordinateUnit : Units.map inversion.toMonoidWithZeroHom.toMonoidHom coordinateUnit = coordinateUnit⁻¹ := by
  apply Units.ext
  change inversion (coordinateUnit : Laurent) = _
  rw [coordinateUnit_val, inversion_coordinate]
theorem inversion_inverseCoordinate : inversion (coordinateUnit⁻¹ : Laurentˣ) = (coordinateUnit : Laurent) := by
  have h := congrArg (fun a : Laurentˣ => (a : Laurent))
    (map_inv (Units.map inversion.toMonoidWithZeroHom.toMonoidHom) coordinateUnit)
  change inversion (coordinateUnit⁻¹ : Laurentˣ) =
    ((Units.map inversion.toMonoidWithZeroHom.toMonoidHom coordinateUnit)⁻¹ : Laurentˣ) at h
  rw [inversion_coordinateUnit, inv_inv] at h
  exact h

theorem inversion_square : inversion.comp inversion = Applications.Matroid.Coefficients.Hom.id Laurent := by
  apply (BandLocalization.homEquiv (Submonoid.powers coordinate)).injective
  apply Subtype.ext
  apply FreeBand.hom_ext
  intro i
  cases i
  change inversion (inversion (inclusion coordinate)) = inclusion coordinate
  rw [inversion_coordinate, inversion_inverseCoordinate, coordinateUnit_val]

def inversionIso : BandCat.of Laurent ≅ BandCat.of Laurent where
  hom := inversion
  inv := inversion
  hom_inv_id := inversion_square
  inv_hom_id := inversion_square
end BandProjectiveLine
namespace BandProjectiveLine
abbrev affineLine := BandScheme.affine Affine
abbrev torus := BandScheme.affine Laurent
def overlapZero : torus ⟶ affineLine := BandScheme.specMap inclusion
instance overlapZero_open : BandSpace.IsOpenImmersion overlapZero :=
  BandScheme.principal_isOpenImmersion Affine coordinate
def inverseSpace : torus ≅ torus := BandScheme.spec.mapIso inversionIso.op
instance inverseSpace_open : BandSpace.IsOpenImmersion inverseSpace.hom := by
  change SheafedSpace.IsOpenImmersion (BandSpace.toBand.map inverseSpace.hom)
  infer_instance
def overlapInfinity : torus ⟶ affineLine := inverseSpace.hom ≫ overlapZero
instance overlapInfinity_open : BandSpace.IsOpenImmersion overlapInfinity := by
  dsimp [overlapInfinity]
  infer_instance
instance nativeOverlapZero_open : SheafedSpace.IsOpenImmersion overlapZero.toMap.toBand := overlapZero_open
instance nativeOverlapInfinity_open : SheafedSpace.IsOpenImmersion overlapInfinity.toMap.toBand := overlapInfinity_open
namespace Gluing
def overlap : Bool → Bool → SheafedSpace BandCat
  | false, false => affineLine.enrichment.sheafedSpace
  | false, true => torus.enrichment.sheafedSpace
  | true, false => torus.enrichment.sheafedSpace
  | true, true => affineLine.enrichment.sheafedSpace
def arrow (a b : Bool) : overlap a b ⟶ affineLine.enrichment.sheafedSpace := by
  cases a <;> cases b
  · exact 𝟙 _
  · exact overlapZero.toMap.toBand
  · exact overlapInfinity.toMap.toBand
  · exact 𝟙 _
instance (a b : Bool) : SheafedSpace.IsOpenImmersion (arrow a b) := by
  cases a <;> cases b <;> dsimp [arrow, overlap] <;> infer_instance
instance (a b c : Bool) : HasPullback (arrow a b) (arrow a c) := by
  cases a <;> cases b <;> cases c <;> dsimp [arrow, overlap] <;> infer_instance
def transition (a b : Bool) : overlap a b ⟶ overlap b a := by
  cases a <;> cases b <;> exact 𝟙 _
def triple (a b c : Bool) : pullback (arrow a b) (arrow a c) ⟶
    pullback (arrow b c) (arrow b a) := by
  cases a <;> cases b <;> cases c <;> dsimp [arrow, overlap]
  · exact 𝟙 _
  · exact (pullbackSymmetry (𝟙 _) overlapZero.toMap.toBand).hom
  · exact pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  · exact pullback.lift (pullback.fst _ _ ≫ overlapInfinity.toMap.toBand) (pullback.snd _ _)
      (by rw [fst_eq_snd_of_mono_eq]; simp)
  · exact pullback.lift (pullback.fst _ _ ≫ overlapZero.toMap.toBand) (pullback.snd _ _)
      (by rw [fst_eq_snd_of_mono_eq]; simp)
  · exact pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  · exact (pullbackSymmetry (𝟙 _) overlapInfinity.toMap.toBand).hom
  · exact 𝟙 _
def data : SheafedSpace.GlueData BandCat where
  J := Bool
  U _ := affineLine.enrichment.sheafedSpace
  V ab := overlap ab.1 ab.2
  f := arrow
  f_id a := by cases a <;> dsimp [arrow, overlap] <;> infer_instance
  t := transition
  t_id a := by cases a <;> rfl
  t' := triple
  t_fac a b c := by
    cases a <;> cases b <;> cases c <;>
      simp [triple, arrow, overlap, transition, fst_eq_snd_of_mono_eq]
  cocycle a b c := by
    cases a <;> cases b <;> cases c <;>
      apply pullback.hom_ext <;>
      simp [triple, arrow, overlap, Category.assoc, fst_eq_snd_of_mono_eq, pullback.condition]
  f_open := by infer_instance
end Gluing
def space : BandSpace.Space := BandSpace.glue Gluing.data
def chart (b : Bool) : affineLine ⟶ space := BandSpace.glueι Gluing.data b
instance chart_open (b : Bool) : BandSpace.IsOpenImmersion (chart b) :=
  BandSpace.glueι_open Gluing.data b
def scheme : BandSpace.Scheme := BandSpace.Scheme.glued Gluing.data
  (fun _ => BandSpace.locallyAffine_affine (BandCat.of Affine))
end BandProjectiveLine

namespace BandProjectiveLine
def zeroTuple : Coordinate → Affine
  | .p12 => 1
  | .p13 => coordinate
  | _ => 0
def infinityTuple : Coordinate → Affine
  | .p12 => coordinate
  | .p13 => 1
  | _ => 0
def zeroPoint : Chart .p12 Affine := ⟨zeroTuple, rfl, by
  simp only [quadric, zeroTuple, mul_zero, null_zero_cons]
  exact null_empty⟩
def infinityPoint : Chart .p13 Affine := ⟨infinityTuple, rfl, by
  simp only [quadric, infinityTuple, mul_zero, null_zero_cons]
  exact null_empty⟩
def zeroClassifyingChart : affineLine ⟶ chartSpace .p12 :=
  BandScheme.specMap ((homEquiv .p12).symm zeroPoint)
def infinityClassifyingChart : affineLine ⟶ chartSpace .p13 :=
  BandScheme.specMap ((homEquiv .p13).symm infinityPoint)
theorem zeroPoint_overlap_unit : IsUnit ((zeroPoint.map inclusion).val .p13) := by
  change IsUnit (inclusion coordinate)
  rw [← coordinateUnit_val]
  exact coordinateUnit.isUnit
theorem points_rechart :
    (zeroPoint.map inclusion).rechart .p13 zeroPoint_overlap_unit = infinityPoint.map inverseCoordinate := by
  have hu : zeroPoint_overlap_unit.unit = coordinateUnit := by
    apply Units.ext
    exact zeroPoint_overlap_unit.unit_spec.trans coordinateUnit_val.symm
  apply Subtype.ext
  funext i
  change inclusion (zeroTuple i) * (↑zeroPoint_overlap_unit.unit⁻¹ : Laurent) = inverseCoordinate (infinityTuple i)
  rw [hu]
  cases i <;> simp only [zeroTuple, infinityTuple, map_one, map_zero, one_mul, zero_mul,
    inverseCoordinate_coordinate, ← coordinateUnit_val, Units.mul_inv]
end BandProjectiveLine
namespace BandProjectiveLine
theorem inversion_inclusion : inversion.comp inclusion = inverseCoordinate := by
  apply Applications.Matroid.Coefficients.Hom.ext
  intro a
  exact BandLocalization.lift_of (Submonoid.powers coordinate) inverseCoordinate _ a

theorem zeroClassifyingChart_overlap :
    affineTargetChartEquiv (BandSpace.locallyAffine_affine (BandCat.of Laurent)) .p12
      (overlapZero ≫ zeroClassifyingChart) = (zeroPoint.map inclusion).map (BandSheaf.constant ⊤) := by
  change homEquiv .p12 (BandAffineMaps.bandGlobalPull
    (BandScheme.specMap inclusion ≫ BandScheme.specMap ((homEquiv .p12).symm zeroPoint))) = _
  rw [← BandScheme.specMap_comp, BandAffineMaps.bandGlobalPull_specMap,
    homEquiv_natural, homEquiv_natural, Equiv.apply_symm_apply]

theorem infinityClassifyingChart_overlap :
    affineTargetChartEquiv (BandSpace.locallyAffine_affine (BandCat.of Laurent)) .p13
      (overlapInfinity ≫ infinityClassifyingChart) =
        (infinityPoint.map inverseCoordinate).map (BandSheaf.constant ⊤) := by
  change homEquiv .p13 (BandAffineMaps.bandGlobalPull
    ((BandScheme.specMap inversion ≫ BandScheme.specMap inclusion) ≫
      BandScheme.specMap ((homEquiv .p13).symm infinityPoint))) = _
  rw [← BandScheme.specMap_comp, inversion_inclusion, ← BandScheme.specMap_comp,
    BandAffineMaps.bandGlobalPull_specMap, homEquiv_natural, homEquiv_natural, Equiv.apply_symm_apply]

theorem classifyingCharts_compatible :
    overlapZero ≫ zeroClassifyingChart ≫ geometryChart .p12 =
      overlapInfinity ≫ infinityClassifyingChart ≫ geometryChart .p13 := by
  have hu : IsUnit ((affineTargetChartEquiv (BandSpace.locallyAffine_affine (BandCat.of Laurent)) .p12
      (overlapZero ≫ zeroClassifyingChart)).val .p13) := by
    rw [zeroClassifyingChart_overlap]
    exact zeroPoint_overlap_unit.map (BandSheaf.constant ⊤).toMonoidWithZeroHom.toMonoidHom
  have h := maps_agree_after_rechart (BandSpace.locallyAffine_affine (BandCat.of Laurent))
    .p12 .p13 (overlapZero ≫ zeroClassifyingChart) (overlapInfinity ≫ infinityClassifyingChart) hu (by
      revert hu
      rw [zeroClassifyingChart_overlap, infinityClassifyingChart_overlap]
      intro hu
      exact ((zeroPoint.map inclusion).rechart_map .p13 zeroPoint_overlap_unit (BandSheaf.constant ⊤)).symm.trans
        (congrArg (fun q => q.map (BandSheaf.constant ⊤)) points_rechart))
  exact (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _))
end BandProjectiveLine
namespace BandProjectiveLine
def chartToGeometry : Bool → (affineLine ⟶ geometry)
  | false => zeroClassifyingChart ≫ geometryChart .p12
  | true => infinityClassifyingChart ≫ geometryChart .p13
theorem chartToGeometry_compatible (a b : Bool) :
    Gluing.data.f a b ≫ BandSpace.toBand.map (chartToGeometry a) =
      Gluing.data.t a b ≫ Gluing.data.f b a ≫ BandSpace.toBand.map (chartToGeometry b) := by
  cases a <;> cases b
  · simp [Gluing.data, Gluing.arrow]
  · have h := congrArg (fun f => BandSpace.toBand.map f) classifyingCharts_compatible
    simp only [Functor.map_comp] at h
    simp only [Functor.map_comp, Gluing.data, Gluing.arrow,
      Gluing.transition, chartToGeometry, Category.id_comp]
    exact h
  · have h := congrArg (fun f => BandSpace.toBand.map f) classifyingCharts_compatible.symm
    simp only [Functor.map_comp] at h
    simp only [Functor.map_comp, Gluing.data, Gluing.arrow,
      Gluing.transition, chartToGeometry, Category.id_comp]
    exact h
  · simp [Gluing.data, Gluing.arrow]
def classifyingMap : space ⟶ geometry :=
  BandSpace.glueDesc Gluing.data chartToGeometry chartToGeometry_compatible

def family : PluckerBandFamilies.Family space.enrichment.sheaf :=
  universalFamily.pullback (ScalarMap.ofSpaceMap classifyingMap)
def tautologicalLine : Line space.enrichment.sheaf := family.line
def sectionS : tautologicalLine.Sections ⊤ := family.sections .p12
def sectionT : tautologicalLine.Sections ⊤ := family.sections .p13
end BandProjectiveLine
namespace BandProjectiveLine
theorem chart_classifying (b : Bool) : chart b ≫ classifyingMap = chartToGeometry b :=
  BandSpace.glueι_desc Gluing.data chartToGeometry chartToGeometry_compatible b
theorem family_classifier : family.classifier (S := scheme) = classifyingMap :=
  PluckerBandFamilies.pullback_classifier (S := scheme) classifyingMap
end BandProjectiveLine

namespace BandProjectiveLine
theorem unit_constant (a : Affineˣ) : ∃ s : ℤˣ,
    (a : Affine) = ((s, 1) : ℤˣ × Multiplicative (PUnit →₀ ℕ)) := by
  have h := a.val_inv
  change (a : Affine) * (↑(a⁻¹) : Affine) = 1 at h
  obtain ⟨f, hf⟩ := WithZero.ne_zero_iff_exists.mp (Units.ne_zero a)
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp (Units.ne_zero a⁻¹)
  rw [← hf, ← hg, ← WithZero.coe_mul, ← WithZero.coe_one] at h
  have hfg : f.2.toAdd + g.2.toAdd = 0 :=
    congrArg (fun k : ℤˣ × Multiplicative (PUnit →₀ ℕ) => k.2.toAdd) (WithZero.coe_injective h)
  have hf0 : f.2.toAdd = 0 := by
    apply Finsupp.ext
    intro i
    have hi := congrArg (fun k : PUnit →₀ ℕ => k i) hfg
    simpa using (Nat.add_eq_zero_iff.mp hi).1
  refine ⟨f.1, ?_⟩
  rw [← hf]
  apply congrArg (fun k : ℤˣ × Multiplicative (PUnit →₀ ℕ) => (k : Affine))
  exact Prod.ext rfl (congrArg Multiplicative.ofAdd hf0)
theorem unit_one_or_epsilon (a : Affineˣ) : (a : Affine) = 1 ∨ (a : Affine) = FreeBand.epsilon PUnit := by
  obtain ⟨s, hs⟩ := unit_constant a
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact Or.inl hs
  · exact Or.inr hs

def evaluateTwo : Hom Affine ℚ := FreeBand.evaluate (fun _ => 2)
def evaluateLaurentTwo : Hom Laurent ℚ :=
  BandLocalization.lift (Submonoid.powers coordinate) evaluateTwo (by
    rintro ⟨a, ⟨n, rfl⟩⟩
    rw [map_pow]
    apply IsUnit.pow
    rw [evaluateTwo, coordinate, FreeBand.evaluate_generator]
    norm_num)
theorem evaluateLaurentTwo_coordinate : evaluateLaurentTwo (inclusion coordinate) = 2 := by
  change evaluateLaurentTwo (BandLocalization.of (Submonoid.powers coordinate) coordinate) = _
  rw [evaluateLaurentTwo, BandLocalization.lift_of]
  exact FreeBand.evaluate_generator _ _
theorem evaluateLaurentTwo_sign : evaluateLaurentTwo (inclusion (FreeBand.epsilon PUnit)) = -1 := by
  rw [← FreeBand.negative_one, inclusion.map_bandNegative, map_one,
    evaluateLaurentTwo.map_bandNegative, map_one]
  exact ring_negative ℚ 1
theorem evaluateLaurentTwo_inverse_sign : evaluateLaurentTwo (inverseCoordinate (FreeBand.epsilon PUnit)) = -1 := by
  rw [← FreeBand.negative_one, inverseCoordinate.map_bandNegative, map_one,
    evaluateLaurentTwo.map_bandNegative, map_one]
  exact ring_negative ℚ 1

theorem coordinate_no_coboundary (a b : Affineˣ) :
    inclusion coordinate ≠ inclusion (a : Affine) * inverseCoordinate (b : Affine) := by
  intro h
  have he := congrArg evaluateLaurentTwo h
  rw [evaluateLaurentTwo_coordinate, map_mul] at he
  rcases unit_one_or_epsilon a with ha | ha <;>
    rcases unit_one_or_epsilon b with hb | hb <;>
    rw [ha, hb] at he <;>
    simp only [map_one, evaluateLaurentTwo_sign, evaluateLaurentTwo_inverse_sign] at he <;> norm_num at he
end BandProjectiveLine
namespace BandProjectiveLine
instance laurentNontrivial : Nontrivial Laurent := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have he := congrArg evaluateLaurentTwo h
  rw [map_zero, map_one] at he
  exact zero_ne_one he
theorem overlap_coordinate_nonzero : inclusion coordinate ≠ 0 := by
  rw [← coordinateUnit_val]
  exact Units.ne_zero coordinateUnit
theorem overlap_square_nonzero : inclusion coordinate * inclusion coordinate ≠ 0 := by
  rw [← coordinateUnit_val, ← Units.val_mul]
  exact Units.ne_zero (coordinateUnit * coordinateUnit)
theorem overlap_square_evaluation :
    evaluateLaurentTwo (inclusion coordinate * inclusion coordinate) = 4 := by
  rw [map_mul, evaluateLaurentTwo_coordinate]
  norm_num
end BandProjectiveLine

namespace BandProjectiveLine
def selected : Bool → Coordinate | false => .p12 | true => .p13
def localTuple : Bool → Coordinate → Affine | false => zeroTuple | true => infinityTuple
def localClassifyingChart (b : Bool) : affineLine ⟶ chartSpace (selected b) := by
  cases b
  · exact zeroClassifyingChart
  · exact infinityClassifyingChart
theorem localClassifyingChart_fac (b : Bool) :
    localClassifyingChart b ≫ geometryChart (selected b) = chartToGeometry b := by cases b <;> rfl

def chartOpen (b : Bool) : Opens space.toMonoid := BandSpace.openImage (chart b)
def chartProjection (b : Bool) : BandSpace.openRestrict space (chartOpen b) ⟶ affineLine :=
  (BandSpace.openImageIso (chart b)).inv
theorem chartProjection_fac (b : Bool) :
    chartProjection b ≫ chart b = BandSpace.openInclusion space (chartOpen b) :=
  BandSpace.openImageIso_inv_map (chart b)
theorem chartOpen_pre (b : Bool) :
    chartOpen b ≤ (ScalarMap.ofSpaceMap classifyingMap).pre (universalOpen (selected b)) := by
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  have h := congrArg (fun f : affineLine ⟶ geometry => f.hom.hom.base y) (chart_classifying b)
  cases b
  · exact ⟨zeroClassifyingChart.hom.hom.base y, h.symm⟩
  · exact ⟨infinityClassifyingChart.hom.hom.base y, h.symm⟩
def chartFrame (b : Bool) : Frame tautologicalLine.action (chartOpen b) :=
  (universalCocycle.pullbackFrame (ScalarMap.ofSpaceMap classifyingMap) universalIndexCover (ULift.up (selected b))).restrict
    (chartOpen_pre b)
def chartUniversalImage (b : Bool) : BandSpace.openRestrict space (chartOpen b) ⟶
    BandSpace.openRestrict geometry (universalOpen (selected b)) :=
  chartProjection b ≫ localClassifyingChart b ≫ (BandSpace.openImageIso (geometryChart (selected b))).hom

theorem chartUniversalImage_fac (b : Bool) :
    BandSpace.openInclusion space (chartOpen b) ≫ classifyingMap =
      chartUniversalImage b ≫ BandSpace.openInclusion geometry (universalOpen (selected b)) := by
  change _ = (chartProjection b ≫ localClassifyingChart b ≫
    (BandSpace.openImageIso (geometryChart (selected b))).hom) ≫ _
  have he := congrArg (fun f => chartProjection b ≫ localClassifyingChart b ≫ f)
    (BandSpace.openImageIso_hom_inclusion (geometryChart (selected b)))
  calc
    _ = chartProjection b ≫ chart b ≫ classifyingMap := by rw [← Category.assoc, chartProjection_fac]
    _ = chartProjection b ≫ chartToGeometry b := by rw [chart_classifying]
    _ = chartProjection b ≫ localClassifyingChart b ≫ geometryChart (selected b) := by rw [localClassifyingChart_fac]
    _ = _ := he.symm.trans (Category.assoc _ _ _).symm

def chartScalarIso (b : Bool) : space.enrichment.obj (chartOpen b) ≅ BandCat.of Affine :=
  BandSpace.openSectionsIso space (chartOpen b) ≪≫
    BandAffineMaps.globalSectionsFunctor.mapIso (BandSpace.openImageIso (chart b)).op ≪≫
      BandScheme.globalIso Affine

theorem chartFrame_native_coefficient (b : Bool) (i : Coordinate) :
    (BandSpace.openSectionsIso space (chartOpen b)).hom
      (((chartFrame b).equiv (chartOpen b) le_rfl).symm
        (tautologicalLine.action.restrict le_top (family.sections i))) =
      BandAffineMaps.bandGlobalPull (chartProjection b ≫ localClassifyingChart b) (Applications.Matroid.PluckerCharts.coordinate (selected b) i) := by
  have h := universal_pull_section_coordinate classifyingMap (selected b) i (chartOpen_pre b)
    (chartUniversalImage b) (chartUniversalImage_fac b)
  have hk : chartUniversalImage b ≫ universalProjection (selected b) le_rfl =
      chartProjection b ≫ localClassifyingChart b := by
    rw [chartUniversalImage, universalProjection_chart]
    change chartProjection b ≫ localClassifyingChart b ≫
      (BandSpace.openImageIso (geometryChart (selected b))).hom ≫
        (BandSpace.openImageIso (geometryChart (selected b))).inv = _
    simp only [(BandSpace.openImageIso (geometryChart (selected b))).hom_inv_id, Category.comp_id]
  rw [hk] at h
  exact h
end BandProjectiveLine
namespace BandProjectiveLine
theorem localClassifyingChart_coordinate (b : Bool) (i : Coordinate) :
    BandAffineMaps.bandGlobalPull (localClassifyingChart b)
      (Applications.Matroid.PluckerCharts.coordinate (selected b) i) = BandSheaf.constant ⊤ (localTuple b i) := by
  cases b
  · change BandAffineMaps.bandGlobalPull (BandScheme.specMap ((homEquiv .p12).symm zeroPoint))
      (Applications.Matroid.PluckerCharts.coordinate .p12 i) = _
    rw [BandAffineMaps.bandGlobalPull_specMap]
    exact congrArg (BandSheaf.constant ⊤) (homEquiv_symm_coordinate .p12 zeroPoint i)
  · change BandAffineMaps.bandGlobalPull (BandScheme.specMap ((homEquiv .p13).symm infinityPoint))
      (Applications.Matroid.PluckerCharts.coordinate .p13 i) = _
    rw [BandAffineMaps.bandGlobalPull_specMap]
    exact congrArg (BandSheaf.constant ⊤) (homEquiv_symm_coordinate .p13 infinityPoint i)
theorem chartFrame_coefficient (b : Bool) (i : Coordinate) :
    (chartScalarIso b).hom (((chartFrame b).equiv (chartOpen b) le_rfl).symm
      (tautologicalLine.action.restrict le_top (family.sections i))) = localTuple b i := by
  change (BandScheme.globalIso Affine).hom
    ((BandSpace.openImageIso (chart b)).hom.toMap.app ⊤
      ((BandSpace.openSectionsIso space (chartOpen b)).hom
        (((chartFrame b).equiv (chartOpen b) le_rfl).symm
          (tautologicalLine.action.restrict le_top (family.sections i))))) = _
  rw [chartFrame_native_coefficient]
  change (BandScheme.globalIso Affine).hom (BandAffineMaps.bandGlobalPull
    ((BandSpace.openImageIso (chart b)).hom ≫ (chartProjection b ≫ localClassifyingChart b))
      (Applications.Matroid.PluckerCharts.coordinate (selected b) i)) = _
  have hc : (BandSpace.openImageIso (chart b)).hom ≫ (chartProjection b ≫ localClassifyingChart b) =
      localClassifyingChart b := by
    rw [chartProjection, Iso.hom_inv_id_assoc]
  rw [hc, localClassifyingChart_coordinate, BandScheme.globalIso_apply]
  exact PointedMonoidSheaf.globalEquiv_sectionOf Affine (localTuple b i)
end BandProjectiveLine
namespace BandProjectiveLine
theorem chartScalar_injective (b : Bool) : Function.Injective (chartScalarIso b).hom := by
  intro x y hxy
  have h := congrArg (chartScalarIso b).inv hxy
  have hc (a : space.enrichment.obj (chartOpen b)) :
      (chartScalarIso b).inv ((chartScalarIso b).hom a) = a :=
    congrArg (fun m : space.enrichment.obj (chartOpen b) ⟶ space.enrichment.obj (chartOpen b) => m a)
      (chartScalarIso b).hom_inv_id
  exact (hc x).symm.trans (h.trans (hc y))
theorem chartFrame_one (b : Bool) :
    (chartFrame b).equiv (chartOpen b) le_rfl 1 =
      tautologicalLine.action.restrict le_top (family.sections (selected b)) := by
  apply ((chartFrame b).equiv (chartOpen b) le_rfl).symm.injective
  rw [Equiv.symm_apply_apply]
  apply chartScalar_injective b
  rw [map_one, chartFrame_coefficient]
  cases b <;> rfl
theorem chartOpen_cover (x : space.toMonoid) : ∃ b, x ∈ chartOpen b := by
  obtain ⟨b, y, rfl⟩ := BandSpace.glueι_jointly_surjective Gluing.data x
  exact ⟨b, y, rfl⟩
theorem two_sections_generate : tautologicalLine.Generates (fun b : Bool => family.sections (selected b)) := by
  intro x
  obtain ⟨b, hb⟩ := chartOpen_cover x
  exact ⟨b, chartOpen b, le_top, hb, chartFrame b, chartFrame_one b⟩
theorem other_sections_zero (i : Coordinate) (hi : i ≠ .p12) (hj : i ≠ .p13) :
    family.sections i = tautologicalLine.action.zero ⊤ := by
  apply tautologicalLine.action.sheaf.eq_of_locally_eq' chartOpen ⊤ (fun _ => homOfLE le_top)
    (by intro x _; exact Opens.mem_iSup.mpr (chartOpen_cover x))
  intro b
  change tautologicalLine.action.restrict le_top (family.sections i) =
    tautologicalLine.action.restrict le_top (tautologicalLine.action.zero ⊤)
  refine Eq.trans ?_ (tautologicalLine.action.restrict_zero (homOfLE (show chartOpen b ≤ ⊤ from le_top))).symm
  apply ((chartFrame b).equiv (chartOpen b) le_rfl).symm.injective
  rw [Frame.symm_zero]
  apply chartScalar_injective b
  rw [chartFrame_coefficient, map_zero]
  cases i <;> cases b <;> first | exact (hi rfl).elim | exact (hj rfl).elim | rfl
end BandProjectiveLine
namespace BandProjectiveLine
def globalCoordinate (b : Bool) (a : space.enrichment.obj ⊤) : Affine :=
  (BandScheme.globalIso Affine).hom ((chart b).toMap.app ⊤ a)
theorem chartScalar_restrict (b : Bool) (a : space.enrichment.obj ⊤) :
    (chartScalarIso b).hom (space.enrichment.presheaf.map (homOfLE (show chartOpen b ≤ ⊤ from le_top)).op a) =
      globalCoordinate b a := by
  change (BandScheme.globalIso Affine).hom
    ((BandSpace.openImageIso (chart b)).hom.toMap.app ⊤
      ((BandSpace.openSectionsIso space (chartOpen b)).hom
        (space.enrichment.presheaf.map (homOfLE le_top).op a))) = _
  have he : (BandSpace.openSectionsIso space (chartOpen b)).hom
      (space.enrichment.presheaf.map (homOfLE (show chartOpen b ≤ ⊤ from le_top)).op a) =
      (BandSpace.openInclusion space (chartOpen b)).toMap.app ⊤ a := by
    change (space.enrichment.presheaf.map _ ≫ space.enrichment.presheaf.map _) a = _
    rw [← space.enrichment.presheaf.map_comp]
    rfl
  refine (congrArg (fun x => (BandScheme.globalIso Affine).hom
    ((BandSpace.openImageIso (chart b)).hom.toMap.app ⊤ x)) he).trans ?_
  change (BandScheme.globalIso Affine).hom
    (((BandSpace.openImageIso (chart b)).hom ≫ BandSpace.openInclusion space (chartOpen b)).toMap.app ⊤ a) = _
  exact congrArg (fun f : affineLine ⟶ space => (BandScheme.globalIso Affine).hom (f.toMap.app ⊤ a))
    (BandSpace.openImageIso_hom_inclusion (chart b))

theorem overlap_chart : overlapZero ≫ chart false = overlapInfinity ≫ chart true := by
  apply BandSpace.toBand.map_injective
  have h := Gluing.data.toGlueData.glue_condition false true
  change (𝟙 _) ≫ overlapInfinity.toMap.toBand ≫ BandSpace.toBand.map (chart true) =
    overlapZero.toMap.toBand ≫ BandSpace.toBand.map (chart false) at h
  rw [Category.id_comp] at h
  exact h.symm

theorem affineSection_map (f : Applications.Matroid.Coefficients.Hom Affine Laurent)
    (s : affineLine.enrichment.obj ⊤) :
    (BandScheme.globalIso Laurent).hom ((BandScheme.specMap f).toMap.app ⊤ s) =
      f ((BandScheme.globalIso Affine).hom s) := by
  rw [BandScheme.globalIso_apply, BandScheme.globalIso_apply]
  change PointedMonoidSheaf.globalEquiv Laurent
    (PointedMonoidSheaf.sectionMap f.toMonoidWithZeroHom ⊤ s) = f (PointedMonoidSheaf.globalEquiv Affine s)
  conv_lhs => rw [← PointedMonoidSheaf.sectionOf_globalEquiv s]
  rw [PointedMonoidSheaf.sectionMap_sectionOf]
  exact PointedMonoidSheaf.globalEquiv_sectionOf Laurent _

theorem overlapInfinity_spec : overlapInfinity = BandScheme.specMap inverseCoordinate := by
  change BandScheme.specMap inversion ≫ BandScheme.specMap inclusion = _
  rw [← BandScheme.specMap_comp, inversion_inclusion]
theorem globalCoordinate_overlap (a : space.enrichment.obj ⊤) :
    inclusion (globalCoordinate false a) = inverseCoordinate (globalCoordinate true a) := by
  have h := congrArg (fun f : torus ⟶ space => (BandScheme.globalIso Laurent).hom (f.toMap.app ⊤ a)) overlap_chart
  change (BandScheme.globalIso Laurent).hom (overlapZero.toMap.app ⊤ ((chart false).toMap.app ⊤ a)) =
    (BandScheme.globalIso Laurent).hom (overlapInfinity.toMap.app ⊤ ((chart true).toMap.app ⊤ a)) at h
  rw [overlapInfinity_spec] at h
  exact ((affineSection_map inclusion _).symm.trans h).trans (affineSection_map inverseCoordinate _)
end BandProjectiveLine
namespace BandProjectiveLine
def chartFrameUnit (b : Bool) (e : Frame tautologicalLine.action ⊤) : Affineˣ :=
  Units.map (chartScalarIso b).hom.toMonoidWithZeroHom.toMonoidHom
    (Frame.transitionUnit (chartFrame b) (e.restrict le_top) (chartOpen b) le_rfl)
theorem globalFrame_coordinates (b : Bool) (e : Frame tautologicalLine.action ⊤) (i : Coordinate) :
    localTuple b i = (chartFrameUnit b e : Affine) *
      globalCoordinate b ((e.equiv ⊤ le_rfl).symm (family.sections i)) := by
  have hc := Frame.coefficient_change (chartFrame b) (e.restrict le_top) (chartOpen b) le_rfl
    (tautologicalLine.action.restrict le_top (family.sections i))
  have hs := congrArg (chartScalarIso b).hom hc
  rw [chartFrame_coefficient, map_mul] at hs
  have he := e.symm_naturality (show chartOpen b ≤ ⊤ from le_top) le_rfl (family.sections i)
  change ((e.restrict le_top).equiv (chartOpen b) le_rfl).symm
    (tautologicalLine.action.restrict le_top (family.sections i)) =
    space.enrichment.presheaf.map (homOfLE (show chartOpen b ≤ ⊤ from le_top)).op
      ((e.equiv ⊤ le_rfl).symm (family.sections i)) at he
  rw [he, chartScalar_restrict] at hs
  exact hs

theorem no_global_frame : ¬ Nonempty (Frame tautologicalLine.action ⊤) := by
  rintro ⟨e⟩
  let beta := (e.equiv ⊤ le_rfl).symm (family.sections .p13)
  have h0 := globalFrame_coordinates false e .p13
  have h1 := globalFrame_coordinates true e .p13
  change coordinate = (chartFrameUnit false e : Affine) * globalCoordinate false beta at h0
  change (1 : Affine) = (chartFrameUnit true e : Affine) * globalCoordinate true beta at h1
  have hb : globalCoordinate true beta = ((chartFrameUnit true e)⁻¹ : Affineˣ) := by
    have h := congrArg (fun x : Affine => (↑((chartFrameUnit true e)⁻¹) : Affine) * x) h1
    simpa only [mul_one, ← mul_assoc, Units.inv_mul, one_mul] using h.symm
  apply coordinate_no_coboundary (chartFrameUnit false e) ((chartFrameUnit true e)⁻¹)
  refine (congrArg inclusion h0).trans ?_
  rw [map_mul, globalCoordinate_overlap, hb]

theorem not_free : ¬ Nonempty (tautologicalLine ≅ Line.free space.enrichment.sheaf) := by
  rintro ⟨e⟩
  exact no_global_frame ⟨(regularFrame space.enrichment.sheaf ⊤).mapIso (Line.actionFunctor.mapIso e.symm)⟩

theorem classifying_not_one_chart (j : Coordinate) (f : space ⟶ chartSpace j) :
    f ≫ geometryChart j ≠ classifyingMap := by
  intro h
  have ht : (⊤ : Opens space.toMonoid) ≤ (ScalarMap.ofSpaceMap classifyingMap).pre (universalOpen j) := by
    intro x _
    exact ⟨f.hom.hom.base x, congrArg (fun g : space ⟶ geometry => g.hom.hom.base x) h⟩
  exact no_global_frame ⟨(universalCocycle.pullbackFrame (ScalarMap.ofSpaceMap classifyingMap)
    universalIndexCover (ULift.up j)).restrict ht⟩
end BandProjectiveLine

namespace BandProjectiveLine
def tensorChartFrame (b : Bool) : Frame (tautologicalLine.tensor tautologicalLine).action (chartOpen b) :=
  tautologicalLine.tensorFrameOnCover tautologicalLine chartOpen chartOpen_cover chartFrame chartFrame b

theorem tensorChartFrame_coefficient (b : Bool) (i j : Coordinate) :
    (chartScalarIso b).hom (((tensorChartFrame b).equiv (chartOpen b) le_rfl).symm
      ((tautologicalLine.tensor tautologicalLine).action.restrict le_top
        (tautologicalLine.tensorPair tautologicalLine ⊤ (family.sections i) (family.sections j)))) =
      localTuple b i * localTuple b j := by
  have hp := tautologicalLine.tensorFrameOnCover_pair tautologicalLine chartOpen chartOpen_cover
    chartFrame chartFrame b (chartOpen b) le_rfl
    (tautologicalLine.action.restrict le_top (family.sections i))
    (tautologicalLine.action.restrict le_top (family.sections j))
  have hr := tautologicalLine.tensorPair_restrict tautologicalLine
    (show chartOpen b ≤ ⊤ from le_top) (family.sections i) (family.sections j)
  refine (congrArg (fun x => (chartScalarIso b).hom
    (((tensorChartFrame b).equiv (chartOpen b) le_rfl).symm x)) hr).trans ?_
  refine (congrArg (chartScalarIso b).hom hp).trans ?_
  rw [map_mul, chartFrame_coefficient, chartFrame_coefficient]

theorem sectionS_tensor_sectionT_ne_zero :
    tautologicalLine.tensorPair tautologicalLine ⊤ sectionS sectionT ≠
      (tautologicalLine.tensor tautologicalLine).action.zero ⊤ := by
  intro h
  have hc := tensorChartFrame_coefficient false .p12 .p13
  change (chartScalarIso false).hom (((tensorChartFrame false).equiv _ _).symm
    ((tautologicalLine.tensor tautologicalLine).action.restrict le_top
      (tautologicalLine.tensorPair tautologicalLine ⊤ sectionS sectionT))) = 1 * coordinate at hc
  rw [h] at hc
  have hz := (tautologicalLine.tensor tautologicalLine).action.restrict_zero (homOfLE (show chartOpen false ≤ ⊤ from le_top))
  change (tautologicalLine.tensor tautologicalLine).action.restrict le_top _ = _ at hz
  have hz2 := congrArg (fun x => (chartScalarIso false).hom (((tensorChartFrame false).equiv (chartOpen false) le_rfl).symm x)) hz
  have hz3 := (tensorChartFrame false).symm_zero (chartOpen false) le_rfl
  have hz4 := congrArg (chartScalarIso false).hom hz3
  have he : (0 : Affine) = coordinate := by
    exact ((chartScalarIso false).hom.toMonoidWithZeroHom.map_zero).symm.trans (hz4.symm.trans (hz2.symm.trans (hc.trans (one_mul coordinate))))
  exact WithZero.coe_ne_zero he.symm

theorem tensor_sections_comm (i j : Coordinate) :
    tautologicalLine.tensorPair tautologicalLine ⊤ (family.sections i) (family.sections j) =
    tautologicalLine.tensorPair tautologicalLine ⊤ (family.sections j) (family.sections i) := by
  apply (tautologicalLine.tensor tautologicalLine).action.sheaf.eq_of_locally_eq' chartOpen ⊤
    (fun _ => homOfLE le_top) (by intro x _; exact Opens.mem_iSup.mpr (chartOpen_cover x))
  intro b
  apply ((tensorChartFrame b).equiv (chartOpen b) le_rfl).symm.injective
  apply chartScalar_injective b
  exact (tensorChartFrame_coefficient b i j).trans ((mul_comm _ _).trans
    (tensorChartFrame_coefficient b j i).symm)
def signedSections : Coordinate → tautologicalLine.Sections ⊤
  | .p12 => sectionS
  | .p13 => sectionT
  | .p14 => tautologicalLine.action.zero ⊤
  | .p23 => tautologicalLine.action.zero ⊤
  | .p24 => sectionS
  | .p34 => sectionT

theorem signedSections_generate : tautologicalLine.Generates signedSections := by
  intro x
  obtain ⟨b, hb⟩ := chartOpen_cover x
  refine ⟨selected b, chartOpen b, le_top, hb, chartFrame b, ?_⟩
  cases b <;> exact chartFrame_one _

theorem signedSections_relation : (tautologicalLine.tensor tautologicalLine).Null
    (relation space.enrichment.sheaf tautologicalLine signedSections) := by
  change (tautologicalLine.tensor tautologicalLine).Null
    (tautologicalLine.tensorPair tautologicalLine ⊤ sectionS sectionT ::ₘ
      (tautologicalLine.tensor tautologicalLine).negative
        (tautologicalLine.tensorPair tautologicalLine ⊤ sectionT sectionS) ::ₘ
      tautologicalLine.tensorPair tautologicalLine ⊤ (tautologicalLine.action.zero ⊤)
        (tautologicalLine.action.zero ⊤) ::ₘ 0)
  have hc := tensor_sections_comm .p13 .p12
  change tautologicalLine.tensorPair tautologicalLine ⊤ sectionT sectionS = _ at hc
  have hz := (tautologicalLine.tensorPairing tautologicalLine).zero_left ⊤
    (tautologicalLine.action.zero ⊤)
  change tautologicalLine.tensorPair tautologicalLine ⊤ (tautologicalLine.action.zero ⊤) _ = _ at hz
  rw [hc, hz, Multiset.cons_swap _ ((tautologicalLine.tensor tautologicalLine).action.zero ⊤),
    Multiset.cons_swap _ ((tautologicalLine.tensor tautologicalLine).action.zero ⊤), Line.null_zero_cons]
  exact (tautologicalLine.tensor tautologicalLine).null_pair _

def signedFamily : Family space.enrichment.sheaf where
  line := tautologicalLine
  sections := signedSections
  generates := signedSections_generate
  relation_null := signedSections_relation
end BandProjectiveLine

namespace BandProjectiveLine
def chartIntersection : Opens space.toMonoid := chartOpen false ⊓ chartOpen true
def lineTransition : (space.enrichment.obj chartIntersection)ˣ :=
  Frame.transitionUnit ((chartFrame false).restrict inf_le_left)
    ((chartFrame true).restrict inf_le_right) chartIntersection le_rfl

theorem chartFrame_one_restrict (b : Bool) (V : Opens space.toMonoid) (h : V ≤ chartOpen b) :
    (chartFrame b).equiv V h 1 = tautologicalLine.action.restrict le_top
      (family.sections (selected b)) := by
  have hn := (chartFrame b).naturality h le_rfl (1 : space.enrichment.obj (chartOpen b))
  have hm := (space.enrichment.sheaf.obj.map (homOfLE h).op).toMonoidWithZeroHom.map_one
  have hn' := hn.trans (congrArg ((chartFrame b).equiv V h) hm)
  exact hn'.symm.trans ((congrArg (tautologicalLine.action.restrict h) (chartFrame_one b)).trans
    (tautologicalLine.action.restrict_restrict h le_top _))

theorem lineTransition_coordinate : (lineTransition : space.enrichment.obj chartIntersection) =
    ((chartFrame false).equiv chartIntersection inf_le_left).symm
      (tautologicalLine.action.restrict le_top sectionT) := by
  rw [lineTransition, Frame.transitionUnit_val]
  change ((chartFrame false).equiv chartIntersection inf_le_left).symm
    ((chartFrame true).equiv chartIntersection inf_le_right 1) = _
  rw [chartFrame_one_restrict]
  rfl

theorem tensorTransition_square :
    Frame.transitionUnit ((tensorChartFrame false).restrict inf_le_left)
      ((tensorChartFrame true).restrict inf_le_right) chartIntersection le_rfl = lineTransition ^ 2 := by
  exact (tautologicalLine.tensorFrameOnCover_transition tautologicalLine chartOpen chartOpen_cover
    chartFrame chartFrame false true chartIntersection inf_le_left inf_le_right).trans (pow_two _).symm
end BandProjectiveLine

namespace BandProjectiveLine
def overlapMap (b : Bool) : torus ⟶ affineLine := if b then overlapInfinity else overlapZero
def overlapToSpace : torus ⟶ space := overlapZero ≫ chart false

theorem overlapMap_chart (b : Bool) : overlapMap b ≫ chart b = overlapToSpace := by
  cases b
  · rfl
  · exact overlap_chart.symm

theorem overlap_pre_chart (b : Bool) : (⊤ : Opens torus.toMonoid) ≤
    (ScalarMap.ofSpaceMap overlapToSpace).pre (chartOpen b) := by
  intro x _
  refine ⟨(overlapMap b).hom.hom.base x, ?_⟩
  exact congrArg (fun f : torus ⟶ space => f.hom.hom.base x) (overlapMap_chart b)

def overlapChartImage (b : Bool) : BandSpace.openRestrict torus ⊤ ⟶
    BandSpace.openRestrict space (chartOpen b) :=
  BandSpace.openInclusion torus ⊤ ≫ overlapMap b ≫ (BandSpace.openImageIso (chart b)).hom

theorem overlapChartImage_fac (b : Bool) : BandSpace.openInclusion torus ⊤ ≫ overlapToSpace =
    overlapChartImage b ≫ BandSpace.openInclusion space (chartOpen b) := by
  change BandSpace.openInclusion torus ⊤ ≫ overlapToSpace =
    (BandSpace.openInclusion torus ⊤ ≫ overlapMap b ≫
      (BandSpace.openImageIso (chart b)).hom) ≫ BandSpace.openInclusion space (BandSpace.openImage (chart b))
  rw [Category.assoc, Category.assoc, BandSpace.openImageIso_hom_inclusion, overlapMap_chart]

theorem overlap_scalar (b : Bool) (a : space.enrichment.obj (chartOpen b)) :
    (ScalarMap.ofSpaceMap overlapToSpace).app (overlap_pre_chart b) a =
      (overlapMap b).toMap.app ⊤
        ((BandSpace.openImageIso (chart b)).hom.toMap.app ⊤
          ((BandSpace.openSectionsIso space (chartOpen b)).hom a)) := by
  have h := BandSpace.openSections_map_square overlapToSpace (overlap_pre_chart b)
    (overlapChartImage b) (overlapChartImage_fac b) a
  have hz := BandSpace.openSections_top torus
    ((overlapMap b).toMap.app ⊤ ((BandSpace.openImageIso (chart b)).hom.toMap.app ⊤
      ((BandSpace.openSectionsIso space (chartOpen b)).hom a)))
  have he := h.trans hz.symm
  have hi := congrArg (fun f => f
    ((ScalarMap.ofSpaceMap overlapToSpace).app (overlap_pre_chart b) a))
    (BandSpace.openSectionsIso torus ⊤).hom_inv_id
  have hj := congrArg (fun f => f
    ((overlapMap b).toMap.app ⊤ ((BandSpace.openImageIso (chart b)).hom.toMap.app ⊤
      ((BandSpace.openSectionsIso space (chartOpen b)).hom a))))
    (BandSpace.openSectionsIso torus ⊤).hom_inv_id
  exact hi.symm.trans ((congrArg (BandSpace.openSectionsIso torus ⊤).inv he).trans hj)
theorem overlap_scalar_zero (a : space.enrichment.obj (chartOpen false)) :
    (BandScheme.globalIso Laurent).hom
      ((ScalarMap.ofSpaceMap overlapToSpace).app (overlap_pre_chart false) a) =
      inclusion ((chartScalarIso false).hom a) := by
  rw [overlap_scalar]
  exact affineSection_map inclusion _

theorem overlap_scalar_infinity (a : space.enrichment.obj (chartOpen true)) :
    (BandScheme.globalIso Laurent).hom
      ((ScalarMap.ofSpaceMap overlapToSpace).app (overlap_pre_chart true) a) =
      inverseCoordinate ((chartScalarIso true).hom a) := by
  rw [overlap_scalar]
  change (BandScheme.globalIso Laurent).hom
    (overlapInfinity.toMap.app ⊤ _) = _
  rw [overlapInfinity_spec]
  exact affineSection_map inverseCoordinate _
end BandProjectiveLine

namespace BandProjectiveLine
def overlapTensorLine := (tautologicalLine.tensor tautologicalLine).pullback (ScalarMap.ofSpaceMap overlapToSpace)
def overlapTensorFrame : Frame overlapTensorLine.action ⊤ :=
  ((tautologicalLine.tensor tautologicalLine).pullbackFrameOnCover (ScalarMap.ofSpaceMap overlapToSpace)
    chartOpen tensorChartFrame chartOpen_cover false).restrict (overlap_pre_chart false)
def overlapTensorSection : overlapTensorLine.Sections ⊤ :=
  overlapTensorLine.action.restrict
    ((overlap_pre_chart false).trans ((ScalarMap.ofSpaceMap overlapToSpace).pre_mono le_top))
    ((tautologicalLine.tensor tautologicalLine).pullbackSection (ScalarMap.ofSpaceMap overlapToSpace) ⊤
      (tautologicalLine.tensorPair tautologicalLine ⊤ sectionS sectionT))
theorem overlapTensorSection_coordinate :
    (BandScheme.globalIso Laurent).hom ((overlapTensorFrame.equiv ⊤ le_rfl).symm overlapTensorSection) =
      inclusion coordinate := by
  have h := (tautologicalLine.tensor tautologicalLine).pullbackFrameOnCover_global_section
    (ScalarMap.ofSpaceMap overlapToSpace) chartOpen tensorChartFrame chartOpen_cover false
    (tautologicalLine.tensorPair tautologicalLine ⊤ sectionS sectionT) ⊤ (overlap_pre_chart false)
  have hc := tensorChartFrame_coefficient false .p12 .p13
  change (chartScalarIso false).hom _ = 1 * coordinate at hc
  exact (congrArg (BandScheme.globalIso Laurent).hom h).trans
    ((overlap_scalar_zero _).trans (congrArg inclusion (hc.trans (one_mul coordinate))))

theorem overlapTensorSection_ne_zero : overlapTensorSection ≠ overlapTensorLine.action.zero ⊤ := by
  intro h
  have hc := overlapTensorSection_coordinate
  rw [h, Frame.symm_zero] at hc
  exact overlap_coordinate_nonzero (((BandScheme.globalIso Laurent).hom.toMonoidWithZeroHom.map_zero).symm.trans hc).symm
end BandProjectiveLine

namespace BandProjectiveLine
def overlapTensorFrameAt (b : Bool) : Frame overlapTensorLine.action ⊤ :=
  ((tautologicalLine.tensor tautologicalLine).pullbackFrameOnCover (ScalarMap.ofSpaceMap overlapToSpace)
    chartOpen tensorChartFrame chartOpen_cover b).restrict (overlap_pre_chart b)
def overlapTensorPair (i j : Applications.Matroid.PluckerCharts.Coordinate) : overlapTensorLine.Sections ⊤ :=
  overlapTensorLine.action.restrict
    ((overlap_pre_chart false).trans ((ScalarMap.ofSpaceMap overlapToSpace).pre_mono le_top))
    ((tautologicalLine.tensor tautologicalLine).pullbackSection (ScalarMap.ofSpaceMap overlapToSpace) ⊤
      (tautologicalLine.tensorPair tautologicalLine ⊤ (family.sections i) (family.sections j)))

theorem overlapTensorPair_coordinate_zero (i j : Applications.Matroid.PluckerCharts.Coordinate) :
    (BandScheme.globalIso Laurent).hom (((overlapTensorFrameAt false).equiv ⊤ le_rfl).symm (overlapTensorPair i j)) =
      inclusion (localTuple false i * localTuple false j) := by
  have h := (tautologicalLine.tensor tautologicalLine).pullbackFrameOnCover_global_section
    (ScalarMap.ofSpaceMap overlapToSpace) chartOpen tensorChartFrame chartOpen_cover false
    (tautologicalLine.tensorPair tautologicalLine ⊤ (family.sections i) (family.sections j)) ⊤ (overlap_pre_chart false)
  exact (congrArg (BandScheme.globalIso Laurent).hom h).trans
    ((overlap_scalar_zero _).trans (congrArg inclusion (tensorChartFrame_coefficient false i j)))

theorem overlapTensorPair_coordinate_infinity (i j : Applications.Matroid.PluckerCharts.Coordinate) :
    (BandScheme.globalIso Laurent).hom (((overlapTensorFrameAt true).equiv ⊤ le_rfl).symm (overlapTensorPair i j)) =
      inverseCoordinate (localTuple true i * localTuple true j) := by
  have h := (tautologicalLine.tensor tautologicalLine).pullbackFrameOnCover_global_section
    (ScalarMap.ofSpaceMap overlapToSpace) chartOpen tensorChartFrame chartOpen_cover true
    (tautologicalLine.tensorPair tautologicalLine ⊤ (family.sections i) (family.sections j)) ⊤ (overlap_pre_chart true)
  exact (congrArg (BandScheme.globalIso Laurent).hom h).trans
    ((overlap_scalar_infinity _).trans (congrArg inverseCoordinate (tensorChartFrame_coefficient true i j)))

theorem laurentScalar_injective : Function.Injective (BandScheme.globalIso Laurent).hom := by
  intro a b h
  have ha := congrArg (fun f => f a) (BandScheme.globalIso Laurent).hom_inv_id
  have hb := congrArg (fun f => f b) (BandScheme.globalIso Laurent).hom_inv_id
  exact ha.symm.trans ((congrArg (BandScheme.globalIso Laurent).inv h).trans hb)

theorem overlapTensorFrameAt_infinity_one :
    (overlapTensorFrameAt true).equiv ⊤ le_rfl 1 = overlapTensorPair .p13 .p13 := by
  apply ((overlapTensorFrameAt true).equiv ⊤ le_rfl).symm.injective
  rw [Equiv.symm_apply_apply]
  apply laurentScalar_injective
  rw [overlapTensorPair_coordinate_infinity]
  change (BandScheme.globalIso Laurent).hom 1 = inverseCoordinate (1 * 1)
  simp only [mul_one, map_one]

theorem overlapTensorTransition_coordinate_square :
    (BandScheme.globalIso Laurent).hom
      (Frame.transitionUnit (overlapTensorFrameAt false) (overlapTensorFrameAt true) ⊤ le_rfl).val =
      inclusion coordinate ^ 2 := by
  rw [Frame.transitionUnit_val, overlapTensorFrameAt_infinity_one, overlapTensorPair_coordinate_zero]
  change inclusion (coordinate * coordinate) = _
  rw [map_mul, pow_two]
end BandProjectiveLine

namespace BandProjectiveLine
def overlapLine := tautologicalLine.pullback (ScalarMap.ofSpaceMap overlapToSpace)
def overlapFrame (b : Bool) : Frame overlapLine.action ⊤ :=
  (tautologicalLine.pullbackFrameOnCover (ScalarMap.ofSpaceMap overlapToSpace)
    chartOpen chartFrame chartOpen_cover b).restrict (overlap_pre_chart b)
def overlapSection (i : Applications.Matroid.PluckerCharts.Coordinate) : overlapLine.Sections ⊤ :=
  overlapLine.action.restrict
    ((overlap_pre_chart false).trans ((ScalarMap.ofSpaceMap overlapToSpace).pre_mono le_top))
    (tautologicalLine.pullbackSection (ScalarMap.ofSpaceMap overlapToSpace) ⊤ (family.sections i))

theorem overlapSection_coordinate_zero (i : Applications.Matroid.PluckerCharts.Coordinate) :
    (BandScheme.globalIso Laurent).hom (((overlapFrame false).equiv ⊤ le_rfl).symm (overlapSection i)) =
      inclusion (localTuple false i) := by
  have h := tautologicalLine.pullbackFrameOnCover_global_section
    (ScalarMap.ofSpaceMap overlapToSpace) chartOpen chartFrame chartOpen_cover false
    (family.sections i) ⊤ (overlap_pre_chart false)
  exact (congrArg (BandScheme.globalIso Laurent).hom h).trans
    ((overlap_scalar_zero _).trans (congrArg inclusion (chartFrame_coefficient false i)))

theorem overlapSection_coordinate_infinity (i : Applications.Matroid.PluckerCharts.Coordinate) :
    (BandScheme.globalIso Laurent).hom (((overlapFrame true).equiv ⊤ le_rfl).symm (overlapSection i)) =
      inverseCoordinate (localTuple true i) := by
  have h := tautologicalLine.pullbackFrameOnCover_global_section
    (ScalarMap.ofSpaceMap overlapToSpace) chartOpen chartFrame chartOpen_cover true
    (family.sections i) ⊤ (overlap_pre_chart true)
  exact (congrArg (BandScheme.globalIso Laurent).hom h).trans
    ((overlap_scalar_infinity _).trans (congrArg inverseCoordinate (chartFrame_coefficient true i)))

theorem overlapFrame_infinity_one :
    (overlapFrame true).equiv ⊤ le_rfl 1 = overlapSection .p13 := by
  apply ((overlapFrame true).equiv ⊤ le_rfl).symm.injective
  rw [Equiv.symm_apply_apply]
  apply laurentScalar_injective
  rw [overlapSection_coordinate_infinity]
  change (BandScheme.globalIso Laurent).hom 1 = inverseCoordinate 1
  simp only [map_one]

theorem overlapTransition_coordinate :
    (BandScheme.globalIso Laurent).hom
      (Frame.transitionUnit (overlapFrame false) (overlapFrame true) ⊤ le_rfl).val = inclusion coordinate := by
  rw [Frame.transitionUnit_val, overlapFrame_infinity_one, overlapSection_coordinate_zero]
  rfl
end BandProjectiveLine

open PointedMonoidAlgebra
namespace BandProjectiveLine
def pointedAffineCoordinate : PointedMonoidAlgebra.Free →*₀ Affine := (freeHomEquiv Affine).symm coordinate
def pointedLaurentCoordinate : PointedMonoidAlgebra.Laurent →*₀ Laurent :=
  (laurentHomEquiv Laurent).symm coordinateUnit

theorem pointedAffineCoordinate_generator : pointedAffineCoordinate generator = coordinate :=
  freeHomEquiv_symm_generator _
theorem pointedLaurentCoordinate_generator : pointedLaurentCoordinate laurentGenerator = inclusion coordinate :=
  (laurentHomEquiv_symm_generator _).trans coordinateUnit_val
theorem pointedCoordinate_inclusion : inclusion.toMonoidWithZeroHom.comp pointedAffineCoordinate =
    pointedLaurentCoordinate.comp PointedMonoidProjectiveLine.coordinateInclusion := by
  apply (freeHomEquiv Laurent).injective
  change inclusion (pointedAffineCoordinate generator) =
    pointedLaurentCoordinate (PointedMonoidProjectiveLine.coordinateInclusion generator)
  rw [pointedAffineCoordinate_generator, PointedMonoidProjectiveLine.coordinateInclusion_generator,
    pointedLaurentCoordinate_generator]

theorem pointedCoordinate_inversion : inversion.toMonoidWithZeroHom.comp pointedLaurentCoordinate =
    pointedLaurentCoordinate.comp PointedMonoidProjectiveLine.inversionMap := by
  apply (laurentHomEquiv Laurent).injective
  apply Units.ext
  change inversion (pointedLaurentCoordinate laurentGenerator) =
    pointedLaurentCoordinate (PointedMonoidProjectiveLine.inversionMap laurentGenerator)
  rw [pointedLaurentCoordinate_generator, inversion_coordinate]
  have hd : PointedMonoidProjectiveLine.inversionMap laurentGenerator * laurentGenerator = 1 := by
    change ((↑(Multiplicative.ofAdd (-1) : Multiplicative ℤ)) : PointedMonoidAlgebra.Laurent) *
      ↑(Multiplicative.ofAdd 1 : Multiplicative ℤ) = 1
    rw [← WithZero.coe_mul]
    rfl
  have hm := congrArg pointedLaurentCoordinate hd
  rw [map_mul, map_one, pointedLaurentCoordinate_generator] at hm
  have hh := congrArg (fun x : Laurent => x * (↑coordinateUnit⁻¹ : Laurent)) hm
  rw [← coordinateUnit_val, mul_assoc, Units.mul_inv, mul_one, one_mul] at hh
  exact hh.symm
def pointedAffineChartMap : affineLine.toMonoid ⟶ PointedMonoidProjectiveLine.affineLine.toSheafedSpace :=
  PointedMonoidSheaf.affineMap pointedAffineCoordinate
def pointedTorusChartMap : torus.toMonoid ⟶ PointedMonoidProjectiveLine.torus.toSheafedSpace :=
  PointedMonoidSheaf.affineMap pointedLaurentCoordinate

theorem pointedChart_inclusion : overlapZero.hom ≫ pointedAffineChartMap =
    pointedTorusChartMap ≫ PointedMonoidProjectiveLine.overlap₀.toHom := by
  change PointedMonoidSheaf.affineMap inclusion.toMonoidWithZeroHom ≫
      PointedMonoidSheaf.affineMap pointedAffineCoordinate =
    PointedMonoidSheaf.affineMap pointedLaurentCoordinate ≫
      PointedMonoidSheaf.affineMap PointedMonoidProjectiveLine.coordinateInclusion
  rw [← PointedMonoidSheaf.affineMap_comp, ← PointedMonoidSheaf.affineMap_comp,
    pointedCoordinate_inclusion]

theorem pointedChart_inversion : inverseSpace.hom.hom ≫ pointedTorusChartMap =
    pointedTorusChartMap ≫ PointedMonoidProjectiveLine.inversion.hom.toHom := by
  change PointedMonoidSheaf.affineMap inversion.toMonoidWithZeroHom ≫
      PointedMonoidSheaf.affineMap pointedLaurentCoordinate =
    PointedMonoidSheaf.affineMap pointedLaurentCoordinate ≫
      PointedMonoidSheaf.affineMap PointedMonoidProjectiveLine.inversionMap
  rw [← PointedMonoidSheaf.affineMap_comp, ← PointedMonoidSheaf.affineMap_comp,
    pointedCoordinate_inversion]

theorem pointedChart_infinity : overlapInfinity.hom ≫ pointedAffineChartMap =
    pointedTorusChartMap ≫ PointedMonoidProjectiveLine.overlapInf.toHom := by
  change (inverseSpace.hom.hom ≫ overlapZero.hom) ≫ pointedAffineChartMap =
    pointedTorusChartMap ≫ (PointedMonoidProjectiveLine.inversion.hom.toHom ≫
      PointedMonoidProjectiveLine.overlap₀.toHom)
  rw [Category.assoc, pointedChart_inclusion, ← Category.assoc, pointedChart_inversion, Category.assoc]
end BandProjectiveLine
