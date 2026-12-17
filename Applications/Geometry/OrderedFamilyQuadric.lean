import Applications.Geometry.OrderedFamilyClassification
import Applications.Geometry.OrderedQuadricGeometry
import Applications.Geometry.PluckerBandFamilies

/-! # The six-section comparison on the original four-label geometry -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite BandScalarSheaf BandLine
namespace Applications.Matroid.PluckerBand
open PluckerCharts (Coordinate)
open PluckerCharts.FieldChart
open Coefficients (Band)

namespace Six
variable {X : TopCat} {O : TopCat.Sheaf BandCat.{0} X} (A : PluckerBandFamilies.Family O)

/-- Alternating extension on the given line, including when it has no global frame. -/
def ordered : Fin 4 → Fin 4 → A.line.Sections ⊤
  | 0,1 => A.sections .p12
  | 0,2 => A.sections .p13
  | 0,3 => A.sections .p14
  | 1,2 => A.sections .p23
  | 1,3 => A.sections .p24
  | 2,3 => A.sections .p34
  | 1,0 => A.line.negative (A.sections .p12)
  | 2,0 => A.line.negative (A.sections .p13)
  | 3,0 => A.line.negative (A.sections .p14)
  | 2,1 => A.line.negative (A.sections .p23)
  | 3,1 => A.line.negative (A.sections .p24)
  | 3,2 => A.line.negative (A.sections .p34)
  | _,_ => A.line.action.zero ⊤

theorem ordered_pair (i : Coordinate) : ordered A (pair i 0) (pair i 1) = A.sections i := by
  cases i <;> rfl

theorem ordered_coeff (j : Coordinate) (a b : Fin 4) :
    ((A.chartFrame j).equiv (A.chartOpen j) le_rfl).symm
      (A.line.action.restrict le_top (ordered A a b)) =
    Signed.ordered (Band.negative 1) (A.chartTuple j) a b := by
  have hn (i : Coordinate) :
      ((A.chartFrame j).equiv (A.chartOpen j) le_rfl).symm
        (A.line.action.restrict le_top (A.line.negative (A.sections i))) =
      Band.negative 1 * A.chartTuple j i := by
    rw [Line.restrict_negative,Line.frame_negative,Band.negative_eq_mul,mul_comm]
    rfl
  have hz : ((A.chartFrame j).equiv (A.chartOpen j) le_rfl).symm
      (A.line.action.restrict le_top (A.line.action.zero ⊤)) = 0 := by
    have h : A.line.action.restrict (show A.chartOpen j ≤ ⊤ from le_top) (A.line.action.zero ⊤) =
        A.line.action.zero (A.chartOpen j) := A.line.action.restrict_zero _
    rw [h,Frame.symm_zero]
  fin_cases a <;> fin_cases b <;> first | rfl | exact hz | exact hn _

def family : Family (Fin 4) 2 O where
  line := A.line
  sections x := ordered A (x 0) (x 1)
  generates x := by
    obtain ⟨i,V,h,hx,hi⟩ := A.generates x
    exact ⟨pair i,V,h,hx,by simpa only [ordered_pair] using hi⟩
  laws := by
    apply (frame_laws_iff A.chartOpen A.chartOpen_cover A.chartFrame _).mpr
    intro j
    refine ⟨extend ⟨A.chartTuple j,A.chartTuple_null j⟩,?_⟩
    funext x
    exact (ordered_coeff A j _ _).symm

theorem family_pair (i : Coordinate) : (family A).sections (pair i) = A.sections i :=
  ordered_pair A i

theorem chartOpen_pair (j : Coordinate) : (family A).chartOpen (pair j) = A.chartOpen j :=
  congrArg A.line.frameLocus (family_pair A j)

theorem chartTuple_pair (j i : Coordinate) :
    O.1.map (homOfLE (le_of_eq (chartOpen_pair A j).symm)).op
      ((family A).chartTuple (pair j) (pair i)) = A.chartTuple j i := by
  rw [(family A).chartTuple_in_frame _ _ _ (A.chartFrame j) (by
    rw [family_pair]; exact A.chartFrame_one j),family_pair]
  rfl

section Classifier
variable {S : BandSpace.Scheme.{0}} (B : PluckerBandFamilies.Family S.space.enrichment.sheaf)

def restriction (j : Coordinate) :=
  quadricChartHom j (Coefficients.Hom.id (ChartAlgebra (pair j)))

theorem inclusion_restrict (j : Coordinate) :
    geometryChart (pair j) ≫ quadricGeometryIso.hom =
      BandScheme.specMap (restriction j) ≫ PluckerCharts.inclusion j := by
  rw [← realize_universal,quadricGeometryIso_chart]
  rfl

theorem classifierChart_pair (j : Coordinate) :
    BandSpace.openRestrictionMap S.space (le_of_eq (chartOpen_pair B j).symm) ≫
      (family B).classifierChart (S := S) (pair j) ≫ BandScheme.specMap (restriction j) =
        B.classifierChart (S := S) j := by
  rw [← Category.assoc]
  apply BandAffineMaps.band_hom_ext
  apply (PluckerCharts.homEquiv j).injective
  apply Subtype.ext
  funext i
  rw [BandAffineMaps.bandGlobalPull_target]
  let F := BandSpace.openRestrictionMap S.space (le_of_eq (chartOpen_pair B j).symm) ≫
    (family B).classifierChart (S := S) (pair j)
  change BandAffineMaps.bandGlobalPull F (restriction j (PluckerCharts.coordinate j i)) =
    BandAffineMaps.bandGlobalPull (B.classifierChart (S := S) j) (PluckerCharts.coordinate j i)
  rw [restriction,quadricChartHom_coordinate]
  change BandAffineMaps.bandGlobalPull F (chartCoordinate (pair j) (pair i)) = _
  unfold F
  rw [Family.classifierChart_restrict_coordinate]
  refine Eq.trans ?_ (B.classifierChart_coordinate j i).symm
  refine Eq.trans ?_ (congrArg (B.chartScalars j) (chartTuple_pair B j i))
  unfold PluckerBandFamilies.Family.chartScalars
  have h : (B.chartOpen j).isOpenEmbedding.functor.obj ⊤ ≤ B.chartOpen j := by
    rintro _ ⟨x, _, rfl⟩; exact x.property
  change _ = (S.space.enrichment.presheaf.map (homOfLE (le_of_eq (chartOpen_pair B j).symm)).op ≫
    S.space.enrichment.presheaf.map (homOfLE h).op) ((family B).chartTuple (pair j) (pair i))
  rw [← S.space.enrichment.presheaf.map_comp]
  rfl

theorem classifier_pair :
    (family B).classifier (S := S) ≫ quadricGeometryIso.hom = B.classifier (S := S) := by
  apply BandSpace.openCover_hom_ext B.chartIndexOpen B.chartIndexSup
  rintro ⟨j⟩
  change BandSpace.openInclusion S.space (B.chartOpen j) ≫ _ =
    BandSpace.openInclusion S.space (B.chartOpen j) ≫ _
  rw [B.classifier_chart,← BandSpace.openRestrictionMap_fac S.space
    (le_of_eq (chartOpen_pair B j).symm),Category.assoc,← Category.assoc
      (BandSpace.openInclusion S.space ((family B).chartOpen (pair j))),
    Family.classifier_chart,Category.assoc,inclusion_restrict,← Category.assoc
      ((family B).classifierChart (S := S) (pair j)),← Category.assoc,
    classifierChart_pair]
  rfl

end Classifier

/-- Under the geometric comparison, the ordered universal family pulls back
to the alternating extension of the original six tautological sections. -/
def universalIso :
    family PluckerBandFamilies.universalFamily ≅
      (universalFamily (Fin 4) 2).pullback (ScalarMap.ofSpaceMap quadricGeometryIso.inv) := by
  let S := PluckerCharts.geometryScheme
  let A := family PluckerBandFamilies.universalFamily
  have h : A.classifier (S := S) = quadricGeometryIso.inv := by
    apply (cancel_mono quadricGeometryIso.hom).mp
    rw [quadricGeometryIso.inv_hom_id]
    exact (classifier_pair (S := S) PluckerBandFamilies.universalFamily).trans
      PluckerBandFamilies.universal_classifier
  rw [← h]
  exact A.universalRecoveryIso (S := S)

end Six
end Applications.Matroid.PluckerBand
