import Applications.Geometry.BandProjectiveLine
import Applications.Geometry.PluckerBandFamilies
import Applications.Geometry.BandAffineMaps
import Examples.BandLine
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum

/-! # Controls for actual six-section scalar-line families -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
open CategoryTheory TopologicalSpace Opposite
open Applications.Matroid.Coefficients Applications.Matroid.PluckerCharts
open BandScalarSheaf BandLine PluckerBandFamilies
namespace Examples.PluckerBandFamilies

/-- All six coordinates are nonzero for k=2 and k=3. -/
def rationalTuple (k : ℚ) : Coordinate → ℚ
  | .p24 => k
  | _ => 1

theorem rational_relation : IsNull (quadric (rationalTuple 2)) := by
  norm_num [quadric, rationalTuple, IsNull, ringNullRelation,
    Multiset.sum_cons, Multiset.sum_zero, ring_negative]

def rationalFamily : Family (BandSpace.affineEnrichment ℚ).sheaf :=
  affineFamily ℚ (rationalTuple 2) .p12 rfl rational_relation

/-- Every rational coordinate in the positive family is nonzero. -/
theorem rational_coordinates_nonzero (i : Coordinate) : rationalTuple 2 i ≠ 0 := by
  cases i <;> norm_num [rationalTuple]

/-- Evaluation of a pure tensor uses the constructed unit isomorphism and
actual affine global-section recovery. -/
theorem rational_tensor_nonzero (i j : Coordinate) :
    (Line.free (BandSpace.affineEnrichment ℚ).sheaf).tensorPair
      (Line.free (BandSpace.affineEnrichment ℚ).sheaf) ⊤
      (constantSections ℚ (rationalTuple 2) i)
      (constantSections ℚ (rationalTuple 2) j) ≠
      ((Line.free (BandSpace.affineEnrichment ℚ).sheaf).tensor
        (Line.free (BandSpace.affineEnrichment ℚ).sheaf)).action.zero ⊤ := by
  intro h
  have he := congrArg ((Line.tensorLeftUnit
    (Line.free (BandSpace.affineEnrichment ℚ).sheaf)).hom.hom.app (op ⊤)) h
  rw [Line.tensorLeftUnit_pair] at he
  have hz := (Line.tensorLeftUnit (Line.free (BandSpace.affineEnrichment ℚ).sheaf)).hom.map_zero ⊤
  have he := he.trans hz
  change BandSheaf.constant ⊤ (rationalTuple 2 i) *
    BandSheaf.constant ⊤ (rationalTuple 2 j) = 0 at he
  have hr := congrArg (PointedMonoidSheaf.globalEquiv ℚ) he
  simp only [map_mul, map_zero] at hr
  change PointedMonoidSheaf.globalEquiv ℚ (PointedMonoidSheaf.sectionOf ℚ ⊤ (rationalTuple 2 i)) *
    PointedMonoidSheaf.globalEquiv ℚ (PointedMonoidSheaf.sectionOf ℚ ⊤ (rationalTuple 2 j)) = 0 at hr
  rw [PointedMonoidSheaf.globalEquiv_sectionOf, PointedMonoidSheaf.globalEquiv_sectionOf] at hr
  exact (mul_ne_zero (rational_coordinates_nonzero i) (rational_coordinates_nonzero j)) hr

/-- The middle signed term is nonzero as well as the two positive terms. -/
theorem rational_signed_tensor_nonzero (i j : Coordinate) :
    ((Line.free (BandSpace.affineEnrichment ℚ).sheaf).tensor
      (Line.free (BandSpace.affineEnrichment ℚ).sheaf)).negative
      ((Line.free (BandSpace.affineEnrichment ℚ).sheaf).tensorPair
        (Line.free (BandSpace.affineEnrichment ℚ).sheaf) ⊤
        (constantSections ℚ (rationalTuple 2) i) (constantSections ℚ (rationalTuple 2) j)) ≠
      ((Line.free (BandSpace.affineEnrichment ℚ).sheaf).tensor
        (Line.free (BandSpace.affineEnrichment ℚ).sheaf)).action.zero ⊤ := by
  intro h
  exact rational_tensor_nonzero i j (((Line.free (BandSpace.affineEnrichment ℚ).sheaf).tensor
    (Line.free (BandSpace.affineEnrichment ℚ).sheaf)).negative_eq_zero_iff _ |>.mp h)

/-- The changed tensor relation is rejected on the actual affine section sheaf. -/
theorem rational_altered_rejected :
    ¬ ((Line.free (BandSpace.affineEnrichment ℚ).sheaf).tensor
      (Line.free (BandSpace.affineEnrichment ℚ).sheaf)).Null
      (relation _ (Line.free (BandSpace.affineEnrichment ℚ).sheaf)
        (constantSections ℚ (rationalTuple 3))) := by
  rw [affine_relation_iff]
  norm_num [quadric, rationalTuple, IsNull, ringNullRelation,
    Multiset.sum_cons, Multiset.sum_zero, ring_negative]

/-- An integral model of the same nonzero relation. -/
def integralTuple : Coordinate → ℤ
  | .p24 => 2
  | _ => 1

theorem integral_relation : IsNull (quadric integralTuple) := by
  norm_num [quadric, integralTuple, IsNull, ringNullRelation,
    Multiset.sum_cons, Multiset.sum_zero, ring_negative]

def integralFamily : Family (BandSpace.affineEnrichment ℤ).sheaf :=
  affineFamily ℤ integralTuple .p12 rfl integral_relation

def reducedFamily : Family (BandSpace.affineEnrichment (ZMod 2)).sheaf :=
  integralFamily.pullback Examples.BandLine.modTwoScalars

theorem reduced_p24_zero : reducedFamily.sections .p24 = reducedFamily.line.action.zero ⊤ :=
  Examples.BandLine.pulled_two_zero

theorem reduced_p12_nonzero : reducedFamily.sections .p12 ≠ reducedFamily.line.action.zero ⊤ := by
  change Examples.BandLine.integerLine.pullbackSection Examples.BandLine.modTwoScalars ⊤
    (PointedMonoidSheaf.sectionOf ℤ ⊤ 1) ≠ _
  rw [map_one]
  exact Examples.BandLine.pulled_one_ne_zero

theorem reduced_still_generates : reducedFamily.line.Generates reducedFamily.sections :=
  reducedFamily.generates

theorem reduced_relation_null :
    (reducedFamily.line.tensor reducedFamily.line).Null
      (relation _ reducedFamily.line reducedFamily.sections) := reducedFamily.relation_null

/-- The affine band criterion rejects two ordinary coprime nonunits. -/
def twoThree : Coordinate → ℤ
  | .p12 => 2
  | .p13 => 3
  | _ => 0

theorem twoThree_not_generating :
    ¬ (Line.free (BandSpace.affineEnrichment ℤ).sheaf).Generates (constantSections ℤ twoThree) := by
  rw [Line.affine_generates_iff ℤ]
  rintro ⟨i, hi⟩
  have hu := ((Line.free (BandSpace.affineEnrichment ℤ).sheaf).isFrameSection_iff_unit
    (regularFrame _ ⊤) _).mp hi
  change IsUnit (PointedMonoidSheaf.sectionOf ℤ ⊤ (twoThree i)) at hu
  have hn := hu.map (PointedMonoidSheaf.globalEquiv ℤ).toMonoidHom
  change IsUnit (PointedMonoidSheaf.globalEquiv ℤ (PointedMonoidSheaf.sectionOf ℤ ⊤ (twoThree i))) at hn
  rw [PointedMonoidSheaf.globalEquiv_sectionOf] at hn
  cases i <;> norm_num [twoThree, Int.isUnit_iff] at hn

/-- Trivial coefficients admit the zero tuple; no global nontriviality is imposed. -/
def trivialFamily : Family (BandSpace.affineEnrichment (ZMod 1)).sheaf :=
  affineFamily (ZMod 1) (fun _ => 0) .p12 (Subsingleton.elim _ _)
    (by norm_num [quadric, IsNull, ringNullRelation, Multiset.sum_cons,
      Multiset.sum_zero, ring_negative])

theorem rational_all_zero_rejected :
    ¬ (Line.free (BandSpace.affineEnrichment ℚ).sheaf).Generates
      (constantSections ℚ (fun _ => 0)) := affine_zero_not_generating ℚ

end Examples.PluckerBandFamilies

namespace Examples.PluckerBandFamilies
theorem recovered_reduction :
    BandAffineMaps.ofGlobal (BandSpace.locallyAffine_affine (BandCat.of (ZMod 2)))
      ((BandSheaf.constant ⊤).comp Examples.BandLine.modTwo) =
        BandScheme.specMap Examples.BandLine.modTwo := by
  apply BandAffineMaps.band_hom_ext
  rw [BandAffineMaps.ofGlobal_globalPull, BandAffineMaps.bandGlobalPull_specMap]
theorem recovered_reduction_kills_two :
    BandAffineMaps.bandGlobalPull
      (BandAffineMaps.ofGlobal (BandSpace.locallyAffine_affine (BandCat.of (ZMod 2)))
        ((BandSheaf.constant ⊤).comp Examples.BandLine.modTwo)) 2 = 0 := by
  rw [BandAffineMaps.ofGlobal_globalPull]
  change PointedMonoidSheaf.sectionOf (ZMod 2) ⊤ (2 : ZMod 2) = 0
  rw [show (2 : ZMod 2) = 0 by decide, map_zero]
def pluckerSchemeAffineTargetEquiv (B : BandCat) :
    (geometryScheme.space ⟶ BandScheme.affine B) ≃ Hom B (geometryScheme.space.enrichment.obj ⊤) :=
  BandAffineMaps.affineTargetEquiv geometryScheme.locallyAffine
end Examples.PluckerBandFamilies

namespace Examples.PluckerBandFamilies
def rationalChart : Chart .p12 ℚ := ⟨rationalTuple 2, rfl, rational_relation⟩
def universalRationalEvaluation : Applications.Matroid.Coefficients.Hom
    (geometry.enrichment.obj (universalOpen .p12)) ℚ :=
  ((homEquiv .p12).symm rationalChart).comp
    ((BandScheme.globalIso (Algebra .p12)).hom.comp
      (((BandSpace.openImageIso (geometryChart .p12)).hom.toMap.app ⊤).comp
        (BandSpace.openSectionsIso geometry (universalOpen .p12)).hom))

theorem universalRationalEvaluation_coordinate (i : Coordinate) :
    universalRationalEvaluation ((universalChart .p12 (universalOpen .p12) le_rfl).val i) =
      rationalTuple 2 i := by
  change (homEquiv .p12).symm rationalChart
    ((BandScheme.globalIso (Algebra .p12)).hom
      ((BandSpace.openImageIso (geometryChart .p12)).hom.toMap.app ⊤
        ((BandSpace.openSectionsIso geometry (universalOpen .p12)).hom
          ((universalChart .p12 (universalOpen .p12) le_rfl).val i)))) = _
  erw [universalChart_original_coordinate, BandScheme.globalIso_apply]
  change (homEquiv .p12).symm rationalChart
    (PointedMonoidSheaf.globalEquiv (Algebra .p12)
      (PointedMonoidSheaf.sectionOf (Algebra .p12) ⊤ (coordinate .p12 i))) = _
  rw [PointedMonoidSheaf.globalEquiv_sectionOf, homEquiv_symm_coordinate]
  rfl

theorem universal_tensor_products_nonzero (i k : Coordinate) :
    universalLine.tensorPair universalLine ⊤ (universalSection i) (universalSection k) ≠
      (universalLine.tensor universalLine).action.zero ⊤ := by
  intro h
  let e := universalLine.tensorFrameOnCover universalLine universalIndexOpen universalIndexCover
    universalCocycle.frame universalCocycle.frame (ULift.up .p12)
  have he := congrArg (fun t => (e.equiv (universalOpen .p12) le_rfl).symm
    ((universalLine.tensor universalLine).action.restrict (show universalOpen .p12 ≤ ⊤ from le_top) t)) h
  erw [Line.tensorPair_restrict, Line.tensorFrameOnCover_pair, universalSection_coefficient,
    universalSection_coefficient] at he
  have hz := (universalLine.tensor universalLine).action.restrict_zero
    (homOfLE (show universalOpen .p12 ≤ ⊤ from le_top))
  have hc := congrArg (e.equiv (universalOpen .p12) le_rfl).symm hz
  have he0 := he.trans (hc.trans (e.symm_zero (universalOpen .p12) le_rfl))
  have hr := congrArg universalRationalEvaluation he0
  rw [map_mul, map_zero, universalRationalEvaluation_coordinate, universalRationalEvaluation_coordinate] at hr
  exact mul_ne_zero (rational_coordinates_nonzero i) (rational_coordinates_nonzero k) hr
end Examples.PluckerBandFamilies
namespace Examples.PluckerBandFamilies
theorem universal_signed_middle_nonzero :
    (universalLine.tensor universalLine).negative
      (universalLine.tensorPair universalLine ⊤ (universalSection .p13) (universalSection .p24)) ≠
        (universalLine.tensor universalLine).action.zero ⊤ := by
  intro h
  exact universal_tensor_products_nonzero .p13 .p24
    (((universalLine.tensor universalLine).negative_eq_zero_iff _).mp h)
end Examples.PluckerBandFamilies

namespace Examples.PluckerBandFamilies
theorem trivial_classes_unique :
    Subsingleton (IsomorphismClass (BandSpace.affineEnrichment (ZMod 1)).sheaf) := by
  let : IsEmpty (PointedMonoidSheaf.sheafedSpace (ZMod 1)).toPresheafedSpace :=
    inferInstanceAs (IsEmpty (PointedMonoidSpectrum.Prime (ZMod 1)))
  exact classes_subsingleton_of_isEmpty

def oneTwoTuple : Coordinate → ℤ
  | .p12 => 1
  | .p13 => 2
  | _ => 0
theorem oneTwo_relation : IsNull (quadric oneTwoTuple) := by
  norm_num [quadric, oneTwoTuple, IsNull, ringNullRelation, Multiset.sum_cons, Multiset.sum_zero, ring_negative]
def oneTwoFamily : Family (BandSpace.affineEnrichment ℤ).sheaf :=
  affineFamily ℤ oneTwoTuple .p12 rfl oneTwo_relation
def oneTwoReduced : Family (BandSpace.affineEnrichment (ZMod 2)).sheaf :=
  oneTwoFamily.pullback Examples.BandLine.modTwoScalars
theorem oneTwoReduced_p13_zero : oneTwoReduced.sections .p13 = oneTwoReduced.line.action.zero ⊤ :=
  Examples.BandLine.pulled_two_zero
theorem oneTwoReduced_p12_nonzero : oneTwoReduced.sections .p12 ≠ oneTwoReduced.line.action.zero ⊤ := by
  change Examples.BandLine.integerLine.pullbackSection Examples.BandLine.modTwoScalars ⊤
    (PointedMonoidSheaf.sectionOf ℤ ⊤ 1) ≠ _
  rw [map_one]
  exact Examples.BandLine.pulled_one_ne_zero
end Examples.PluckerBandFamilies
namespace Examples.PluckerBandFamilies
abbrev trivialClassification : Unique (IsomorphismClass (BandSpace.affineEnrichment (ZMod 1)).sheaf) where
  default := Quotient.mk _ trivialFamily
  uniq _ := trivial_classes_unique.elim _ _
theorem oneTwoReduced_other_zero (i : Coordinate) (hi : i ≠ .p12) :
    oneTwoReduced.sections i = oneTwoReduced.line.action.zero ⊤ := by
  cases i
  · exact (hi rfl).elim
  · exact oneTwoReduced_p13_zero
  all_goals
    change Examples.BandLine.integerLine.pullbackSection Examples.BandLine.modTwoScalars ⊤
      (PointedMonoidSheaf.sectionOf ℤ ⊤ 0) = _
    rw [map_zero]
    exact (Examples.BandLine.integerLine.pullUnit Examples.BandLine.modTwoScalars).map_zero ⊤
end Examples.PluckerBandFamilies

namespace Examples.PluckerBandFamilies
open Applications.Matroid.PluckerCharts PluckerBandFamilies
example (S : BandSpace.Scheme.{u}) :
    IsomorphismClass S.space.enrichment.sheaf ≃ (S.space ⟶ Lifted.geometry.{u}) :=
  classificationEquiv (GP := liftedPresentation.{u}) S
example : familyClasses.{u} ≅ uliftYoneda.{u+1}.obj Lifted.geometryScheme.{u} :=
  classificationNatIso (GP := liftedPresentation.{u})
example (S : BandSpace.Scheme.{0}) :
    IsomorphismClass S.space.enrichment.sheaf ≃ (S.space ⟶ geometry) :=
  classificationEquiv (GP := originalPresentation) S
example (S T : BandSpace.Scheme.{u}) (f : S.space ⟶ T.space)
    (q : IsomorphismClass T.space.enrichment.sheaf) :
    classificationEquiv (GP := liftedPresentation.{u}) S
      (pullbackClasses (BandScalarSheaf.ScalarMap.ofSpaceMap f) q) =
    f ≫ classificationEquiv (GP := liftedPresentation.{u}) T q :=
  classificationEquiv_naturality (GP := liftedPresentation.{u}) f q

example : Lifted.geometryScheme.{0} ≅ geometryScheme := liftedOriginalComparison
end Examples.PluckerBandFamilies

namespace Examples.PluckerBandFamilies
open BandProjectiveLine DisplayOpenActionData
def projectiveDisplayData : LineData space.enrichment.sheaf chartOpen := ofGlobalLine tautologicalLine
def projectiveDisplayLine : Line space.enrichment.sheaf := (fixedSiteLineFunctor chartOpen_cover).obj projectiveDisplayData
def projectiveDisplayRecovery : projectiveDisplayLine ≅ tautologicalLine :=
  (fixedSiteLineNatIso chartOpen_cover).app projectiveDisplayData ≪≫ globalLineRecovery tautologicalLine chartOpen_cover
theorem projectiveDisplay_not_free : ¬ Nonempty (projectiveDisplayLine ≅ Line.free space.enrichment.sheaf) := by
  rintro ⟨e⟩
  exact not_free ⟨projectiveDisplayRecovery.symm ≪≫ e⟩
def projectiveDisplayTensorRecovery :
    (fixedSiteLineFunctor chartOpen_cover).obj (tensorLineData chartOpen_cover projectiveDisplayData projectiveDisplayData) ≅
      tautologicalLine.tensor tautologicalLine :=
  (fixedSiteTensor chartOpen_cover projectiveDisplayData projectiveDisplayData).symm ≪≫
    Line.tensorIso projectiveDisplayLine projectiveDisplayLine projectiveDisplayRecovery projectiveDisplayRecovery
theorem projectiveDisplayTensor_nonzero :
    projectiveDisplayTensorRecovery.inv.hom.app (op ⊤)
      (tautologicalLine.tensorPair tautologicalLine ⊤ sectionS sectionT) ≠
    ((fixedSiteLineFunctor chartOpen_cover).obj (tensorLineData chartOpen_cover projectiveDisplayData projectiveDisplayData)).action.zero ⊤ := by
  intro h
  have he := congrArg (fun a => a.hom.app (op ⊤)
      (tautologicalLine.tensorPair tautologicalLine ⊤ sectionS sectionT)) projectiveDisplayTensorRecovery.inv_hom_id
  have hz := congrArg (projectiveDisplayTensorRecovery.hom.hom.app (op ⊤)) h
  exact sectionS_tensor_sectionT_ne_zero (he.symm.trans (hz.trans (projectiveDisplayTensorRecovery.hom.map_zero ⊤)))
end Examples.PluckerBandFamilies

namespace Examples.PluckerBandFamilies
open BandProjectiveLine NativeOpenActionData
def projectiveNativeData : LineData space.enrichment.sheaf chartOpen := ⟨ofGlobal tautologicalLine.action,
      ofGlobal_regular tautologicalLine⟩
def projectiveRefinement (i : Bool × Bool) : Opens space.toMonoid := chartOpen i.1 ⊓ chartOpen i.2
theorem projectiveRefinement_le (i : Bool × Bool) : projectiveRefinement i ≤ chartOpen i.1 := inf_le_left
theorem projectiveRefinement_cover (x : space.toMonoid) : ∃ i, x ∈ projectiveRefinement i := by
  obtain ⟨i, hi⟩ := chartOpen_cover x
  exact ⟨(i,i), hi, hi⟩
def projectiveChartScalar := ScalarMap.openEmbedding (chartOpen false).isOpenEmbedding space.enrichment.sheaf
theorem projective_refinementPullback_tensor :
    (pullbackDataFunctor projectiveRefinement_cover projectiveChartScalar).map (refinementTensor
      projectiveRefinement Prod.fst projectiveRefinement_le chartOpen_cover projectiveRefinement_cover
      projectiveNativeData projectiveNativeData).hom ≫
      (pullbackTensorData projectiveRefinement_cover projectiveChartScalar (refinementLineData
      projectiveRefinement Prod.fst projectiveRefinement_le chartOpen_cover projectiveNativeData)
      (refinementLineData projectiveRefinement Prod.fst projectiveRefinement_le chartOpen_cover
      projectiveNativeData)).hom ≫
      tensorLineDataMap (pullback_cover projectiveRefinement_cover projectiveChartScalar)
        (refinementPullback projectiveChartScalar projectiveRefinement Prod.fst projectiveRefinement_le
      chartOpen_cover projectiveRefinement_cover projectiveNativeData).hom (refinementPullback
      projectiveChartScalar projectiveRefinement Prod.fst projectiveRefinement_le chartOpen_cover
      projectiveRefinement_cover projectiveNativeData).hom =
    (refinementPullback projectiveChartScalar projectiveRefinement Prod.fst projectiveRefinement_le
      chartOpen_cover projectiveRefinement_cover (tensorLineData chartOpen_cover projectiveNativeData
      projectiveNativeData)).hom ≫
      (refinementFunctor (fun j => projectiveChartScalar.pre (projectiveRefinement j)) Prod.fst (fun j =>
      projectiveChartScalar.pre_mono (projectiveRefinement_le j))
        (pullback_cover chartOpen_cover projectiveChartScalar) (pullback_cover projectiveRefinement_cover
      projectiveChartScalar)).map (pullbackTensorData chartOpen_cover projectiveChartScalar
      projectiveNativeData projectiveNativeData).hom ≫
      (refinementTensor (fun j => projectiveChartScalar.pre (projectiveRefinement j)) Prod.fst (fun j =>
      projectiveChartScalar.pre_mono (projectiveRefinement_le j))
        (pullback_cover chartOpen_cover projectiveChartScalar) (pullback_cover projectiveRefinement_cover
      projectiveChartScalar) (pullbackLineData chartOpen_cover projectiveChartScalar projectiveNativeData)
      (pullbackLineData chartOpen_cover projectiveChartScalar projectiveNativeData)).hom :=
  refinementPullback_tensor projectiveChartScalar projectiveRefinement Prod.fst projectiveRefinement_le
    chartOpen_cover projectiveRefinement_cover projectiveNativeData projectiveNativeData
end Examples.PluckerBandFamilies
