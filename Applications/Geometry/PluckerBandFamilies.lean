import Applications.Matroid.PluckerChartField
import Applications.Matroid.Krasner
import Applications.Geometry.BandLinePullback
import Applications.Geometry.BandAffineMaps
import Applications.Geometry.PluckerBandGeometry

/-! # Independently defined six-section band families

A family is an intrinsic scalar line, labelled global sections, local
frame generation and the exact tensor-square Plücker null relation. Objects
and their section-preserving maps precede isomorphism classes and classification.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open Applications.Matroid.Coefficients Applications.Matroid.PluckerCharts
open BandScalarSheaf BandLine
universe u

namespace PluckerBandFamilies
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X)

/-- The three tensor terms retain their labels, multiplicities and sign. -/
def relation (L : Line O) (s : Coordinate → L.Sections ⊤) : Multiset ((L.tensor L).Sections ⊤) :=
  L.tensorPair L ⊤ (s .p12) (s .p34) ::ₘ
    (L.tensor L).negative (L.tensorPair L ⊤ (s .p13) (s .p24)) ::ₘ
    L.tensorPair L ⊤ (s .p14) (s .p23) ::ₘ 0

/-- The geometric family predicate is independent of any representing scheme,
chosen global frame, normalized chart tuple or recovery equivalence. -/
structure Family where
  line : Line O
  sections : Coordinate → line.Sections ⊤
  generates : line.Generates sections
  relation_null : (line.tensor line).Null (relation O line sections)

variable {O}
namespace Family

/-- All scalar-linear section-preserving maps are retained before taking
isomorphisms or a quotient. No invertibility is assumed here. -/
structure Hom (A B : Family O) where
  linear : A.line ⟶ B.line
  section_eq (i : Coordinate) : linear.hom.app (op ⊤) (A.sections i) = B.sections i

namespace Hom

@[ext] theorem ext {A B : Family O} (f g : Hom A B) : f = g := by
  have h : f.linear = g.linear := A.line.hom_ext_of_generates A.sections A.generates
    (fun i => (f.section_eq i).trans (g.section_eq i).symm)
  cases f
  cases g
  cases h
  rfl

def id (A : Family O) : Hom A A where
  linear := 𝟙 A.line
  section_eq _ := rfl

def comp {A B C : Family O} (f : Hom A B) (g : Hom B C) : Hom A C where
  linear := f.linear ≫ g.linear
  section_eq i := by
    change g.linear.hom.app (op ⊤) (f.linear.hom.app (op ⊤) (A.sections i)) = _
    rw [f.section_eq, g.section_eq]

end Hom

instance : Category (Family O) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext _ _
  comp_id _ := Hom.ext _ _
  assoc _ _ _ := Hom.ext _ _

instance {A B : Family O} : Subsingleton (A ⟶ B) := ⟨Hom.ext⟩

/-- A section-preserving line isomorphism is specified independently of the
family category, and compared with categorical isomorphisms below. -/
structure LineIso (A B : Family O) where
  lineIso : A.line ≅ B.line
  section_eq (i : Coordinate) : lineIso.hom.hom.app (op ⊤) (A.sections i) = B.sections i

namespace LineIso

def toIso {A B : Family O} (e : LineIso A B) : A ≅ B where
  hom := ⟨e.lineIso.hom, e.section_eq⟩
  inv := ⟨e.lineIso.inv, by
    intro i
    rw [← e.section_eq i]
    exact congrArg (fun f : A.line ⟶ A.line => f.hom.app (op ⊤) (A.sections i)) e.lineIso.hom_inv_id⟩
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

def ofIso {A B : Family O} (e : A ≅ B) : LineIso A B where
  lineIso := {
    hom := e.hom.linear
    inv := e.inv.linear
    hom_inv_id := congrArg (fun f : A ⟶ A => f.linear) e.hom_inv_id
    inv_hom_id := congrArg (fun f : B ⟶ B => f.linear) e.inv_hom_id }
  section_eq := e.hom.section_eq

end LineIso

/-- Generation derives uniqueness, rather than making it an isomorphism field. -/
theorem section_preserving_iso_unique {A B : Family O} (e f : A ≅ B) : e = f := by
  apply Iso.ext
  exact Subsingleton.elim _ _

instance isomorphismSetoid : Setoid (Family O) where
  r A B := Nonempty (A ≅ B)
  iseqv := ⟨fun A => ⟨Iso.refl A⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

end Family

/-- Isomorphism classes are formed only after the intrinsic objects and maps. -/
def IsomorphismClass (O : TopCat.Sheaf BandCat.{u} X) := Quotient (Family.isomorphismSetoid (O := O))

/-- The relation is exact in every tensor-square frame. -/
theorem relation_iff_frame (A : Family O) (e : Frame (A.line.tensor A.line).action ⊤) :
    (A.line.tensor A.line).Null (relation O A.line A.sections) ↔
      IsNull ((relation O A.line A.sections).map (e.equiv ⊤ le_rfl).symm) :=
  (A.line.tensor A.line).null_iff_frame e _

/-- The exact relation in a free line recovers the scalar quadric through
the constructed tensor unit isomorphism. -/
theorem free_relation_iff (q : Coordinate → O.1.obj (op ⊤)) :
    ((Line.free O).tensor (Line.free O)).Null (relation O (Line.free O) q) ↔ IsNull (quadric q) := by
  have hm : (relation O (Line.free O) q).map ((Line.tensorLeftUnit (Line.free O)).hom.hom.app (op ⊤)) =
      quadric q := by
    simp only [relation, Multiset.map_cons, Multiset.map_zero, Line.map_negative,
      Line.tensorLeftUnit_pair, Line.free_negative]
    change q .p12 * q .p34 ::ₘ Band.negative (q .p13 * q .p24) ::ₘ q .p14 * q .p23 ::ₘ 0 = _
    have hn : Band.negative (q .p13 * q .p24) = Band.negative (1 : O.1.obj (op ⊤)) * q .p13 * q .p24 :=
      (Band.negative_eq_mul _).trans (by ac_rfl)
    rw [hn]
    rfl
  rw [Line.null_iff_iso (Line.tensorLeftUnit (Line.free O)), hm]
  exact Line.free_null_iff _

/-- A normalized null tuple gives a family of sections of the free line.
The public family definition itself permits nontrivial lines and changing frames. -/
def freeFamily (q : Coordinate → O.1.obj (op ⊤)) (j : Coordinate)
    (hj : q j = 1) (hq : IsNull (quadric q)) : Family O where
  line := Line.free O
  sections := q
  generates x := by
    refine ⟨j, ⊤, le_rfl, trivial, regularFrame O ⊤, ?_⟩
    change (1 : O.1.obj (op ⊤)) = (Line.free O).action.restrict le_rfl (q j)
    rw [Action.restrict_refl, hj]
  relation_null := (free_relation_iff q).mpr hq

/-- The empty base imposes no nonemptiness side condition on families. -/
def emptyFamily [IsEmpty X] (L : Line O) (s : Coordinate → L.Sections ⊤) : Family O where
  line := L
  sections := s
  generates x := isEmptyElim x
  relation_null x := isEmptyElim x

section Pullback
variable {Y : TopCat.{u}} {R : TopCat.Sheaf BandCat.{u} Y}
    (A : Family O) (f : ScalarMap O R)

/-- The tensor comparison transports the full signed relation term by term. -/
theorem pullback_relation :
    ((relation O A.line A.sections).map ((A.line.tensor A.line).pullbackSection f ⊤)).map
      ((A.line.pullbackTensor A.line f).hom.hom.app (op (f.pre ⊤))) =
    relation R (A.line.pullback f) (fun i => A.line.pullbackSection f ⊤ (A.sections i)) := by
  simp only [relation, Multiset.map_cons, Multiset.map_zero,
    Line.pullbackSection_negative, Line.map_negative]
  refine congrArg₂ Multiset.cons (A.line.pullbackTensor_pair A.line f ⊤ _ _) ?_
  exact congrArg₂ (fun b c => b ::ₘ c ::ₘ (0 : Multiset _))
    (congrArg ((A.line.pullback f).tensor (A.line.pullback f)).negative
      (A.line.pullbackTensor_pair A.line f ⊤ _ _))
    (A.line.pullbackTensor_pair A.line f ⊤ _ _)

/-- Scalar-changing pullback of independently defined families. Generation
and the tensor null relation are proved, rather than supplied as extra data. -/
def Family.pullback : Family R where
  line := A.line.pullback f
  sections i := A.line.pullbackSection f ⊤ (A.sections i)
  generates := A.line.pullback_generates f A.sections A.generates
  relation_null := by
    have h := Line.map_null (A.line.pullbackTensor A.line f).hom
      ((A.line.tensor A.line).pullbackSection_null f A.relation_null)
    rw [pullback_relation A f] at h
    exact h

def Family.pullbackMap {B : Family O} (g : A ⟶ B) : A.pullback f ⟶ B.pullback f where
  linear := A.line.pullbackMap f g.linear
  section_eq i := (A.line.pullbackMap_section f g.linear ⊤ (A.sections i)).trans
    (congrArg (B.line.pullbackSection f ⊤) (g.section_eq i))

def pullbackFunctor : Family O ⥤ Family R where
  obj A := A.pullback f
  map g := Family.pullbackMap _ f g
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def Family.pullbackIdentity : A.pullback (ScalarMap.id O) ≅ A :=
  Family.LineIso.toIso {
    lineIso := A.line.pullbackId
    section_eq i := A.line.pullbackId_section ⊤ (A.sections i) }

def Family.pullbackComposition {Z : TopCat.{u}} {S : TopCat.Sheaf BandCat.{u} Z}
    (g : ScalarMap R S) : (A.pullback f).pullback g ≅ A.pullback (f.comp g) :=
  Family.LineIso.toIso {
    lineIso := A.line.pullbackComp f g
    section_eq i := A.line.pullbackCompMap_section f g ⊤ (A.sections i) }

/-- Isomorphism classes inherit geometric pullback after the family maps
and their identity/composition comparisons have been constructed. -/
def pullbackClasses : IsomorphismClass O → IsomorphismClass R :=
  Quotient.map (fun A => A.pullback f) (fun _ _ ⟨e⟩ => ⟨(pullbackFunctor f).mapIso e⟩)

end Pullback

section Affine
variable (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B]

/-- Actual constant sections, retaining labels before any common-unit quotient. -/
def constantSections (q : Coordinate → B) : Coordinate →
    (Line.free (BandSpace.affineEnrichment B).sheaf).Sections ⊤ :=
  fun i => BandSheaf.constant ⊤ (q i)

theorem affine_relation_iff (q : Coordinate → B) :
    ((Line.free (BandSpace.affineEnrichment B).sheaf).tensor
      (Line.free (BandSpace.affineEnrichment B).sheaf)).Null
        (relation _ (Line.free (BandSpace.affineEnrichment B).sheaf) (constantSections B q)) ↔
      IsNull (quadric q) := by
  rw [free_relation_iff]
  constructor
  · intro h
    have hn := (BandScheme.globalIso B).hom.map_null h
    change IsNull ((quadric (fun i => BandSheaf.constant (B := B) ⊤ (q i))).map (BandScheme.globalIso B).hom) at hn
    rw [quadric_map] at hn
    have he : (fun i => (BandScheme.globalIso B).hom (BandSheaf.constant (B := B) ⊤ (q i))) = q := by
      funext i
      rw [BandScheme.globalIso_apply]
      change PointedMonoidSheaf.globalEquiv B (PointedMonoidSheaf.sectionOf B ⊤ (q i)) = q i
      exact PointedMonoidSheaf.globalEquiv_sectionOf B (q i)
    rw [he] at hn
    exact hn
  · intro h
    have hn := (BandSheaf.constant (B := B) ⊤).map_null h
    change IsNull ((quadric q).map (BandSheaf.constant (B := B) ⊤)) at hn
    rw [quadric_map] at hn
    exact hn

def affineFamily (q : Coordinate → B) (j : Coordinate) (hj : q j = 1) (hq : IsNull (quadric q)) :
    Family (BandSpace.affineEnrichment B).sheaf :=
  freeFamily (constantSections B q) j
    (by change BandSheaf.constant ⊤ (q j) = 1; rw [hj, (BandSheaf.constant ⊤).map_one])
    ((free_relation_iff _).mp ((affine_relation_iff B q).mpr hq))

/-- The all-zero tuple is excluded on every nontrivial affine band base. -/
theorem affine_zero_not_generating [Nontrivial B] :
    ¬ (Line.free (BandSpace.affineEnrichment B).sheaf).Generates
      (constantSections B (fun _ => 0)) := by
  rw [Line.affine_generates_iff B]
  rintro ⟨i, hi⟩
  have hu := ((Line.free (BandSpace.affineEnrichment B).sheaf).isFrameSection_iff_unit
    (regularFrame _ ⊤) _).mp hi
  change IsUnit (PointedMonoidSheaf.sectionOf B ⊤ 0) at hu
  have hn := hu.map (PointedMonoidSheaf.globalEquiv B).toMonoidHom
  change IsUnit (PointedMonoidSheaf.globalEquiv B (PointedMonoidSheaf.sectionOf B ⊤ 0)) at hn
  rw [PointedMonoidSheaf.globalEquiv_sectionOf] at hn
  exact not_isUnit_zero hn

end Affine
end PluckerBandFamilies

/-! Normalized affine chart maps are derived from the intrinsic family. -/
namespace PluckerBandFamilies.Family
open BandLine Applications.Matroid.PluckerCharts
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (A : Family O)
def chartOpen (j : Coordinate) : Opens X := A.line.frameLocus (A.sections j)
theorem chartOpen_cover (x : X) : ∃ j, x ∈ A.chartOpen j := by
  apply Opens.mem_iSup.mp
  change x ∈ iSup (fun j => A.line.frameLocus (A.sections j))
  have hcover : iSup (fun j => A.line.frameLocus (A.sections j)) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨j, V, hV, hy, hj⟩ := A.generates y
    exact Opens.mem_iSup.mpr ⟨j, A.line.le_frameLocus (A.sections j) hj hy⟩
  rw [hcover]
  trivial
def chartFrame (j : Coordinate) : Frame A.line.action (A.chartOpen j) :=
  (A.line.frameLocus_isFrameSection (A.sections j)).choose
theorem chartFrame_one (j : Coordinate) :
    (A.chartFrame j).equiv (A.chartOpen j) le_rfl 1 =
      A.line.action.restrict (show A.chartOpen j ≤ ⊤ from le_top) (A.sections j) :=
  (A.line.frameLocus_isFrameSection (A.sections j)).choose_spec

def chartTuple (j i : Coordinate) : O.1.obj (op (A.chartOpen j)) :=
  ((A.chartFrame j).equiv (A.chartOpen j) le_rfl).symm
    (A.line.action.restrict le_top (A.sections i))
theorem chartTuple_self (j : Coordinate) : A.chartTuple j j = 1 := by
  unfold chartTuple
  rw [← A.chartFrame_one j, Equiv.symm_apply_apply]

theorem chartTuple_null (j : Coordinate) : IsNull (quadric (A.chartTuple j)) := by
  let cover : ∀ x : X, ∃ i : ULift.{u} Coordinate, x ∈ A.chartOpen i.down := by
    intro x
    obtain ⟨i, hi⟩ := A.chartOpen_cover x
    exact ⟨⟨i⟩, hi⟩
  let e := A.line.tensorFrameOnCover A.line (fun i : ULift.{u} Coordinate => A.chartOpen i.down)
    cover (fun i => A.chartFrame i.down) (fun i => A.chartFrame i.down) ⟨j⟩
  have hn := (A.line.tensor A.line).null_restrict (show A.chartOpen j ≤ ⊤ from le_top) A.relation_null
  have he := ((A.line.tensor A.line).null_iff_frame e _).mp hn
  have eq : ((relation O A.line A.sections).map
      ((A.line.tensor A.line).action.restrict (show A.chartOpen j ≤ ⊤ from le_top))).map
        (e.equiv (A.chartOpen j) le_rfl).symm = quadric (A.chartTuple j) := by
    simp only [relation, Multiset.map_cons, Multiset.map_zero, Line.restrict_negative,
      Line.tensorPair_restrict]
    erw [Line.frame_negative]
    rw [Line.tensorFrameOnCover_pair, Line.tensorFrameOnCover_pair, Line.tensorFrameOnCover_pair]
    change A.chartTuple j .p12 * A.chartTuple j .p34 ::ₘ
      Band.negative (A.chartTuple j .p13 * A.chartTuple j .p24) ::ₘ
        A.chartTuple j .p14 * A.chartTuple j .p23 ::ₘ 0 = _
    rw [Band.negative_eq_mul]
    simp only [quadric]
    congr 2
    ac_rfl
  rw [eq] at he
  exact he
end PluckerBandFamilies.Family
namespace PluckerBandFamilies.Family
open BandLine Applications.Matroid.PluckerCharts
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (A : Family O)
def normalizedChart (j : Coordinate) : Chart j (O.1.obj (op (A.chartOpen j))) :=
  ⟨A.chartTuple j, A.chartTuple_self j, A.chartTuple_null j⟩

theorem chartTuple_restrict (j i : Coordinate) {V : Opens X} (h : V ≤ A.chartOpen j) :
    O.1.map (homOfLE h).op (A.chartTuple j i) =
      ((A.chartFrame j).equiv V h).symm (A.line.action.restrict le_top (A.sections i)) := by
  unfold chartTuple
  rw [← Frame.symm_naturality, Action.restrict_restrict]

theorem chartTuple_overlap_unit (j k : Coordinate) {V : Opens X}
    (hj : V ≤ A.chartOpen j) (hk : V ≤ A.chartOpen k) :
    IsUnit (O.1.map (homOfLE hj).op (A.chartTuple j k)) := by
  rw [A.chartTuple_restrict]
  apply (A.line.isFrameSection_iff_unit ((A.chartFrame j).restrict hj) _).mp
  exact (A.line.le_frameLocus_iff (A.sections k) V).mp hk

theorem chartTuple_change (j k i : Coordinate) {V : Opens X}
    (hj : V ≤ A.chartOpen j) (hk : V ≤ A.chartOpen k) :
    O.1.map (homOfLE hj).op (A.chartTuple j i) =
      O.1.map (homOfLE hj).op (A.chartTuple j k) *
        O.1.map (homOfLE hk).op (A.chartTuple k i) := by
  rw [A.chartTuple_restrict, A.chartTuple_restrict, A.chartTuple_restrict]
  have he : (A.chartFrame k).equiv V hk 1 =
      A.line.action.restrict (show V ≤ ⊤ from le_top) (A.sections k) := by
    have h := (A.chartFrame k).naturality hk le_rfl (1 : O.1.obj (op (A.chartOpen k)))
    rw [A.chartFrame_one, Action.restrict_restrict, (O.1.map (homOfLE hk).op).map_one] at h
    exact h.symm
  have h := Frame.coefficient_change ((A.chartFrame j).restrict hj)
    ((A.chartFrame k).restrict hk) V le_rfl (A.line.action.restrict le_top (A.sections i))
  rw [Frame.transitionUnit_val] at h
  change ((A.chartFrame j).equiv V hj).symm _ =
    ((A.chartFrame j).equiv V hj).symm ((A.chartFrame k).equiv V hk 1) * _ at h
  rw [he] at h
  exact h
end PluckerBandFamilies.Family
namespace PluckerBandFamilies.Family
open BandLine Applications.Matroid.PluckerCharts
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (A : Family O)
theorem normalizedChart_rechart (j k : Coordinate) {V : Opens X}
    (hj : V ≤ A.chartOpen j) (hk : V ≤ A.chartOpen k) :
    ((A.normalizedChart j).map (O.1.map (homOfLE hj).op)).rechart k
      (A.chartTuple_overlap_unit j k hj hk) =
        (A.normalizedChart k).map (O.1.map (homOfLE hk).op) := by
  apply Subtype.ext
  funext i
  change O.1.map (homOfLE hj).op (A.chartTuple j i) *
    (↑(A.chartTuple_overlap_unit j k hj hk).unit⁻¹ : O.1.obj (op V)) =
      O.1.map (homOfLE hk).op (A.chartTuple k i)
  rw [A.chartTuple_change j k i hj hk]
  calc
    _ = O.1.map (homOfLE hk).op (A.chartTuple k i) *
        (O.1.map (homOfLE hj).op (A.chartTuple j k) *
          (↑(A.chartTuple_overlap_unit j k hj hk).unit⁻¹ : O.1.obj (op V))) := by ac_rfl
    _ = _ := by rw [(A.chartTuple_overlap_unit j k hj hk).mul_val_inv, mul_one]
end PluckerBandFamilies.Family
namespace PluckerBandFamilies.Family
open BandLine Applications.Matroid.PluckerCharts
variable {S : BandSpace.Scheme.{u}} (A : Family S.space.enrichment.sheaf)
def chartScalars (j : Coordinate) : Applications.Matroid.Coefficients.Hom (S.space.enrichment.obj (A.chartOpen j))
    ((BandSpace.openRestrict S.space (A.chartOpen j)).enrichment.obj ⊤) :=
  S.space.enrichment.presheaf.map (homOfLE (show
    (A.chartOpen j).isOpenEmbedding.functor.obj ⊤ ≤ A.chartOpen j from by
      rintro _ ⟨x, _, rfl⟩
      exact x.property)).op

def liftedClassifierChart (j : Coordinate) :
    BandSpace.openRestrict S.space (A.chartOpen j) ⟶
      BandScheme.affine (BandUniverse.Lift.{0,u} (Algebra j)) :=
  BandAffineMaps.ofGlobal (BandSpace.LocallyAffine.of_openImmersion
    (BandSpace.openInclusion S.space (A.chartOpen j)) S.locallyAffine)
      (((homEquiv j).symm ((A.normalizedChart j).map (A.chartScalars j))).comp BandUniverse.down)

theorem liftedClassifierChart_coordinate (j i : Coordinate) :
    BandAffineMaps.bandGlobalPull (A.liftedClassifierChart j) (BandUniverse.up (coordinate j i)) =
      A.chartScalars j (A.chartTuple j i) := by
  rw [liftedClassifierChart, BandAffineMaps.ofGlobal_globalPull]
  change (homEquiv j).symm ((A.normalizedChart j).map (A.chartScalars j)) (coordinate j i) = _
  rw [homEquiv_symm_coordinate]
  rfl
end PluckerBandFamilies.Family
section GeometryFamilies
variable [GP : Applications.Matroid.PluckerCharts.GeometryPresentation.{u}]
local notation "geometryScheme" => GP.scheme
local notation "chartSpace" => (fun j => BandScheme.affine (GP.chartBand j))
local notation "overlapSpace" => (fun j k => BandScheme.affine (GP.overlapBand j k))
local notation "geometryChart" => GP.chart
local notation "geometryChart_covers" => GP.chart_covers
local notation "coordinate" => GP.coordinate
local notation "homEquiv" => GP.homEquiv
local notation "homEquiv_symm_coordinate" => GP.homEquiv_symm_coordinate
local notation "overlapHomEquiv" => GP.overlapHomEquiv
local notation "overlapι" => (fun j k => BandScheme.specMap (GP.overlapUnit j k))
local notation "transitionMap" => (fun j k => BandScheme.specMap (GP.transition j k))
local notation "transition_evaluation" => GP.transition_evaluation
local notation "overlapCoordinate" => (fun j k i => GP.overlapUnit j k (GP.coordinate j i))
local notation "geometryOverlapIsLimit" => GP.overlap_limit

namespace PluckerBandFamilies.Family
open BandLine Applications.Matroid.PluckerCharts
variable {S : BandSpace.Scheme.{u}} (A : Family S.space.enrichment.sheaf)
def classifierChart (j : Coordinate) :
    BandSpace.openRestrict S.space (A.chartOpen j) ⟶ chartSpace j :=
  BandAffineMaps.ofGlobal (BandSpace.LocallyAffine.of_openImmersion
    (BandSpace.openInclusion S.space (A.chartOpen j)) S.locallyAffine)
      ((homEquiv j).symm ((A.normalizedChart j).map (A.chartScalars j)))

theorem classifierChart_coordinate (j i : Coordinate) :
    BandAffineMaps.bandGlobalPull (A.classifierChart j) (coordinate j i) =
      A.chartScalars j (A.chartTuple j i) := by
  rw [classifierChart, BandAffineMaps.ofGlobal_globalPull, homEquiv_symm_coordinate]
  rfl
end PluckerBandFamilies.Family

/-! The forward geometric map uses the original chart overlaps. -/
namespace Applications.Matroid.PluckerCharts
variable {X : BandSpace.Space.{u}} (hX : BandSpace.LocallyAffine X)
def affineTargetChartEquiv (j : Coordinate) :
    (X ⟶ chartSpace j) ≃ Chart j (X.enrichment.obj ⊤) :=
  (BandAffineMaps.affineTargetEquiv hX).trans (homEquiv j)
def affineTargetOverlapEquiv (j k : Coordinate) :
    (X ⟶ overlapSpace j k) ≃ OverlapPoint j k (X.enrichment.obj ⊤) :=
  (BandAffineMaps.affineTargetEquiv hX).trans (overlapHomEquiv j k)
theorem affineTargetOverlap_chart (j k : Coordinate) (F : X ⟶ overlapSpace j k) :
    affineTargetChartEquiv hX j (F ≫ overlapι j k) =
      (affineTargetOverlapEquiv hX j k F).val := by
  apply Subtype.ext
  funext i
  change BandAffineMaps.bandGlobalPull (F ≫ BandScheme.specMap _) (coordinate j i) =
    BandAffineMaps.bandGlobalPull F (overlapCoordinate j k i)
  rw [BandAffineMaps.bandGlobalPull_target]
  rfl

theorem affineTargetOverlap_transition (j k : Coordinate) (F : X ⟶ overlapSpace j k) :
    affineTargetOverlapEquiv hX k j (F ≫ transitionMap j k) =
      overlapPointEquiv j k (affineTargetOverlapEquiv hX j k F) := by
  change overlapHomEquiv k j (BandAffineMaps.bandGlobalPull (F ≫ BandScheme.specMap _)) = _
  rw [BandAffineMaps.bandGlobalPull_target]
  exact GP.transition_evaluation j k (BandAffineMaps.bandGlobalPull F)

theorem maps_agree_after_rechart (j k : Coordinate) (F : X ⟶ chartSpace j) (G : X ⟶ chartSpace k)
    (hu : IsUnit ((affineTargetChartEquiv hX j F).val k))
    (he : (affineTargetChartEquiv hX j F).rechart k hu = affineTargetChartEquiv hX k G) :
    F ≫ geometryChart j = G ≫ geometryChart k := by
  let P : OverlapPoint j k (X.enrichment.obj ⊤) := ⟨affineTargetChartEquiv hX j F, hu⟩
  let H := (affineTargetOverlapEquiv hX j k).symm P
  have hH : affineTargetOverlapEquiv hX j k H = P :=
    (affineTargetOverlapEquiv hX j k).apply_symm_apply P
  have hF : H ≫ overlapι j k = F := by
    apply (affineTargetChartEquiv hX j).injective
    rw [affineTargetOverlap_chart, hH]
  have hG : (H ≫ transitionMap j k) ≫ overlapι k j = G := by
    apply (affineTargetChartEquiv hX k).injective
    rw [affineTargetOverlap_chart, affineTargetOverlap_transition, hH]
    exact he
  rw [← hF, ← hG]
  simp only [Category.assoc]
  congr 1
  exact GP.overlap_comm j k
end Applications.Matroid.PluckerCharts

namespace PluckerBandFamilies.Family
open BandLine Applications.Matroid.PluckerCharts
variable {S : BandSpace.Scheme.{u}} (A : Family S.space.enrichment.sheaf)
theorem classifierChart_restrict_coordinate (j i : Coordinate) {V : Opens S.space.toMonoid}
    (h : V ≤ A.chartOpen j) :
    BandAffineMaps.bandGlobalPull (BandSpace.openRestrictionMap S.space h ≫ A.classifierChart j)
      (coordinate j i) = S.space.enrichment.presheaf.map
        (homOfLE (show V.isOpenEmbedding.functor.obj ⊤ ≤ A.chartOpen j from by
          rintro _ ⟨x, _, rfl⟩; exact h x.property)).op (A.chartTuple j i) := by
  rw [BandAffineMaps.bandGlobalPull_comp]
  change (BandSpace.openRestrictionMap S.space h).toMap.app ⊤
    (BandAffineMaps.bandGlobalPull (A.classifierChart j) (coordinate j i)) = _
  rw [A.classifierChart_coordinate, BandSpace.openRestrictionMap_app_top]
  change (S.space.enrichment.presheaf.map _ ≫ S.space.enrichment.presheaf.map _) (A.chartTuple j i) = _
  rw [← S.space.enrichment.presheaf.map_comp]
  rfl
end PluckerBandFamilies.Family
namespace PluckerBandFamilies.Family
open BandLine Applications.Matroid.PluckerCharts
variable {S : BandSpace.Scheme.{u}} (A : Family S.space.enrichment.sheaf)
theorem classifierChart_restrict (j : Coordinate) {V : Opens S.space.toMonoid}
    (h : V ≤ A.chartOpen j) :
    affineTargetChartEquiv (BandSpace.LocallyAffine.of_openImmersion
      (BandSpace.openInclusion S.space V) S.locallyAffine) j
      (BandSpace.openRestrictionMap S.space h ≫ A.classifierChart j) =
        (A.normalizedChart j).map (S.space.enrichment.presheaf.map
          (homOfLE (show V.isOpenEmbedding.functor.obj ⊤ ≤ A.chartOpen j from by
            rintro _ ⟨x, _, rfl⟩; exact h x.property)).op) := by
  apply Subtype.ext
  funext i
  exact A.classifierChart_restrict_coordinate j i h

theorem classifierChart_compatible (j k : Coordinate) :
    BandSpace.openRestrictionMap S.space (show A.chartOpen j ⊓ A.chartOpen k ≤ A.chartOpen j from inf_le_left) ≫
      (A.classifierChart j ≫ geometryChart j) =
    BandSpace.openRestrictionMap S.space (show A.chartOpen j ⊓ A.chartOpen k ≤ A.chartOpen k from inf_le_right) ≫
      (A.classifierChart k ≫ geometryChart k) := by
  let V := A.chartOpen j ⊓ A.chartOpen k
  let P := BandSpace.openRestrict S.space V
  have hP : BandSpace.LocallyAffine P := BandSpace.LocallyAffine.of_openImmersion
    (BandSpace.openInclusion S.space V) S.locallyAffine
  let F := BandSpace.openRestrictionMap S.space (show V ≤ A.chartOpen j from inf_le_left) ≫ A.classifierChart j
  let G := BandSpace.openRestrictionMap S.space (show V ≤ A.chartOpen k from inf_le_right) ≫ A.classifierChart k
  have hj : V.isOpenEmbedding.functor.obj ⊤ ≤ A.chartOpen j := by
    rintro _ ⟨x, _, rfl⟩; exact x.property.1
  have hk : V.isOpenEmbedding.functor.obj ⊤ ≤ A.chartOpen k := by
    rintro _ ⟨x, _, rfl⟩; exact x.property.2
  have hF : affineTargetChartEquiv hP j F =
      (A.normalizedChart j).map (S.space.enrichment.presheaf.map (homOfLE hj).op) :=
    A.classifierChart_restrict j inf_le_left
  have hG : affineTargetChartEquiv hP k G =
      (A.normalizedChart k).map (S.space.enrichment.presheaf.map (homOfLE hk).op) :=
    A.classifierChart_restrict k inf_le_right
  have hu : IsUnit ((affineTargetChartEquiv hP j F).val k) := by
    rw [hF]
    exact A.chartTuple_overlap_unit j k hj hk
  have he : (affineTargetChartEquiv hP j F).rechart k hu = affineTargetChartEquiv hP k G := by
    simp only [hF, hG]
    exact A.normalizedChart_rechart j k hj hk
  exact (Category.assoc _ _ _).symm.trans
    ((maps_agree_after_rechart hP j k F G hu he).trans (Category.assoc _ _ _))

def chartIndexOpen (j : ULift.{u} Coordinate) := A.chartOpen j.down
omit GP in
theorem chartIndexCover (x : S.space.toMonoid) : ∃ j, x ∈ A.chartIndexOpen j := by
  obtain ⟨j, hj⟩ := A.chartOpen_cover x
  exact ⟨ULift.up j, hj⟩
omit GP in
theorem chartIndexSup : iSup A.chartIndexOpen = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr (A.chartIndexCover x)
def classifier : S.space ⟶ GP.scheme.space :=
  BandSpace.glueOpenCover A.chartIndexOpen A.chartIndexSup
    (fun j => A.classifierChart j.down ≫ geometryChart j.down)
    (fun j k => A.classifierChart_compatible j.down k.down)

theorem classifier_chart (j : Coordinate) :
    BandSpace.openInclusion S.space (A.chartOpen j) ≫ A.classifier (S := S) =
      A.classifierChart j ≫ geometryChart j := by
  exact BandSpace.glueOpenCover_fac A.chartIndexOpen A.chartIndexSup
    (fun j => A.classifierChart j.down ≫ geometryChart j.down)
    (fun j k => A.classifierChart_compatible j.down k.down) (ULift.up j)
end PluckerBandFamilies.Family

namespace PluckerBandFamilies.Family
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {A B : Family O}
omit GP in
theorem Hom.locally_frame_preimage (f : A ⟶ B) (x : X) :
    ∃ (W : Opens X), x ∈ W ∧ ∃ (_e : Frame A.line.action W) (d : Frame B.line.action W)
      (s : A.line.Sections W), f.linear.hom.app (op W) s = d.equiv W le_rfl 1 := by
  obtain ⟨i, U, hU, hx, ⟨d, hd⟩⟩ := B.generates x
  obtain ⟨V, hV, hxV, ⟨e⟩⟩ := A.line.exists_frame x hx
  refine ⟨V, hxV, e, d.restrict hV, A.line.action.restrict le_top (A.sections i), ?_⟩
  rw [f.linear.naturality, f.section_eq]
  have he := d.naturality hV le_rfl (1 : O.1.obj (op U))
  rw [hd, Action.restrict_restrict, (O.1.map (homOfLE hV).op).map_one] at he
  exact he

def Hom.lineIso (f : A ⟶ B) : A.line ≅ B.line := by
  choose W hx e d s hs using f.locally_frame_preimage
  have hb : ∀ x V (h : V ≤ W x), Function.Bijective (f.linear.hom.app (op V)) := by
    intro x V h
    apply Line.bijective_of_frame_preimage f.linear ((e x).restrict h) ((d x).restrict h)
      (A.line.action.restrict h (s x))
    rw [f.linear.naturality, hs x, (d x).naturality, (O.1.map (homOfLE h).op).map_one]
    rfl
  let E := LocalHom.isoOfLocallyBijective (U := W) f.linear hb (fun x => ⟨x, hx x⟩)
  exact { hom := E.hom, inv := E.inv, hom_inv_id := E.hom_inv_id, inv_hom_id := E.inv_hom_id }

def Hom.toIso (f : A ⟶ B) : A ≅ B :=
  LineIso.toIso { lineIso := f.lineIso, section_eq := f.section_eq }

instance (f : A ⟶ B) : IsIso f := by
  change IsIso f.toIso.hom
  infer_instance
end PluckerBandFamilies.Family

namespace PluckerBandFamilies.Family
open Applications.Matroid.PluckerCharts
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {A B : Family O}
omit GP in
theorem chartFrame_one_restrict (A : Family O) (j : Coordinate) {V : Opens X} (h : V ≤ A.chartOpen j) :
    (A.chartFrame j).equiv V h 1 = A.line.action.restrict (show V ≤ ⊤ from le_top) (A.sections j) := by
  have he := (A.chartFrame j).naturality h le_rfl (1 : O.1.obj (op (A.chartOpen j)))
  rw [A.chartFrame_one, Action.restrict_restrict, (O.1.map (homOfLE h).op).map_one] at he
  exact he.symm

omit GP in
theorem Hom.chartOpen_eq (f : A ⟶ B) (j : Coordinate) : A.chartOpen j = B.chartOpen j := by
  have h := Line.frameLocus_iso f.lineIso (A.sections j)
  change B.line.frameLocus (f.linear.hom.app (op ⊤) (A.sections j)) = A.chartOpen j at h
  rw [f.section_eq] at h
  exact h.symm

omit GP in
theorem Hom.chartTuple_eq (f : A ⟶ B) (j i : Coordinate) {V : Opens X}
    (hA : V ≤ A.chartOpen j) (hB : V ≤ B.chartOpen j) :
    O.1.map (homOfLE hA).op (A.chartTuple j i) = O.1.map (homOfLE hB).op (B.chartTuple j i) := by
  rw [A.chartTuple_restrict, B.chartTuple_restrict]
  have hf : f.linear.hom.app (op V) ((A.chartFrame j).equiv V hA 1) =
      (B.chartFrame j).equiv V hB 1 := by
    rw [A.chartFrame_one_restrict, B.chartFrame_one_restrict, f.linear.naturality, f.section_eq]
  have h := Line.frameCoefficient_map f.linear ((A.chartFrame j).restrict hA)
    ((B.chartFrame j).restrict hB) hf (A.line.action.restrict le_top (A.sections i))
  rw [f.linear.naturality, f.section_eq] at h
  exact h.symm
end PluckerBandFamilies.Family
namespace PluckerBandFamilies.Family
open Applications.Matroid.PluckerCharts
variable {S : BandSpace.Scheme.{u}} {A B : Family S.space.enrichment.sheaf}
theorem Hom.classifier_eq (f : A ⟶ B) : A.classifier = B.classifier := by
  apply BandSpace.openCover_hom_ext A.chartIndexOpen A.chartIndexSup
  rintro ⟨j⟩
  have hAB : A.chartOpen j ≤ B.chartOpen j := le_of_eq (f.chartOpen_eq j)
  have hc : A.classifierChart j = BandSpace.openRestrictionMap S.space hAB ≫ B.classifierChart j := by
    apply BandAffineMaps.band_hom_ext
    apply (homEquiv j).injective
    apply Subtype.ext
    funext i
    change BandAffineMaps.bandGlobalPull (A.classifierChart j) (coordinate j i) =
      BandAffineMaps.bandGlobalPull (BandSpace.openRestrictionMap S.space hAB ≫ B.classifierChart j) (coordinate j i)
    rw [A.classifierChart_coordinate, B.classifierChart_restrict_coordinate]
    exact f.chartTuple_eq j i (by rintro _ ⟨x, _, rfl⟩; exact x.property)
      (by rintro _ ⟨x, _, rfl⟩; exact hAB x.property)
  change BandSpace.openInclusion S.space (A.chartOpen j) ≫ A.classifier =
    BandSpace.openInclusion S.space (A.chartOpen j) ≫ B.classifier
  rw [A.classifier_chart, hc, Category.assoc]
  rw [← BandSpace.openRestrictionMap_fac S.space hAB, Category.assoc, B.classifier_chart]
end PluckerBandFamilies.Family
namespace PluckerBandFamilies
open Applications.Matroid.PluckerCharts
def classifyingMap (S : BandSpace.Scheme.{u}) :
    IsomorphismClass S.space.enrichment.sheaf → (S.space ⟶ GP.scheme.space) :=
  Quotient.lift (fun A => A.classifier) (by
    intro A B h
    obtain ⟨e⟩ := h
    exact e.hom.classifier_eq)
end PluckerBandFamilies

open CategoryTheory.Limits AlgebraicGeometry

namespace Applications.Matroid.PluckerCharts
variable {X : BandSpace.Space.{u}} (hX : BandSpace.LocallyAffine X)
theorem rechart_of_maps_agree (j k : Coordinate) (F : X ⟶ chartSpace j) (G : X ⟶ chartSpace k)
    (he : F ≫ geometryChart j = G ≫ geometryChart k) :
    ∃ hu : IsUnit ((affineTargetChartEquiv hX j F).val k),
      (affineTargetChartEquiv hX j F).rechart k hu = affineTargetChartEquiv hX k G := by
  let s := PullbackCone.mk F G he
  let H : X ⟶ overlapSpace j k := (geometryOverlapIsLimit j k).lift s
  have hF : H ≫ overlapι j k = F := (geometryOverlapIsLimit j k).fac s WalkingCospan.left
  have hG : (H ≫ transitionMap j k) ≫ overlapι k j = G :=
    (geometryOverlapIsLimit j k).fac s WalkingCospan.right
  let P := affineTargetOverlapEquiv hX j k H
  have hf : affineTargetChartEquiv hX j F = P.val := by
    rw [← hF, affineTargetOverlap_chart]
  have hg : affineTargetChartEquiv hX k G = (overlapPointEquiv j k P).val := by
    rw [← hG, affineTargetOverlap_chart, affineTargetOverlap_transition]
  have hu : IsUnit ((affineTargetChartEquiv hX j F).val k) := by rw [hf]; exact P.property
  refine ⟨hu, ?_⟩
  simp only [hf, hg]
  rfl
end Applications.Matroid.PluckerCharts

namespace PluckerBandFamilies
open Applications.Matroid.PluckerCharts
def universalOpen (j : Coordinate) : Opens GP.scheme.space.toMonoid := BandSpace.openImage (geometryChart j)
theorem universalOpen_cover (x : GP.scheme.space.toMonoid) : ∃ j, x ∈ universalOpen j := by
  obtain ⟨j, p, hp⟩ := geometryChart_covers x
  exact ⟨j, p, hp⟩
def universalProjection (j : Coordinate) {V : Opens GP.scheme.space.toMonoid} (h : V ≤ universalOpen j) :
    BandSpace.openRestrict GP.scheme.space V ⟶ chartSpace j :=
  BandSpace.liftOpen (geometryChart j) (BandSpace.openInclusion GP.scheme.space V) (by
    rintro _ ⟨x, rfl⟩; exact h x.property)
theorem universalProjection_fac (j : Coordinate) {V : Opens GP.scheme.space.toMonoid} (h : V ≤ universalOpen j) :
    universalProjection j h ≫ geometryChart j = BandSpace.openInclusion GP.scheme.space V :=
  BandSpace.liftOpen_fac _ _ _
theorem universalProjection_restrict (j : Coordinate) {V W : Opens GP.scheme.space.toMonoid}
    (h : V ≤ W) (hW : W ≤ universalOpen j) :
    BandSpace.openRestrictionMap GP.scheme.space h ≫ universalProjection j hW =
      universalProjection j (h.trans hW) := by
  apply (cancel_mono (geometryChart j)).mp
  rw [Category.assoc, universalProjection_fac, BandSpace.openRestrictionMap_fac, universalProjection_fac]

def universalChart (j : Coordinate) (V : Opens GP.scheme.space.toMonoid) (h : V ≤ universalOpen j) :
    Chart j (GP.scheme.space.enrichment.obj V) :=
  (affineTargetChartEquiv (BandSpace.LocallyAffine.of_openImmersion
    (BandSpace.openInclusion GP.scheme.space V) GP.scheme.locallyAffine) j
      (universalProjection j h)).map (BandSpace.openSectionsIso GP.scheme.space V).inv

theorem universalChart_restrict (j : Coordinate) {V W : Opens GP.scheme.space.toMonoid}
    (h : V ≤ W) (hW : W ≤ universalOpen j) :
    (universalChart j W hW).map (GP.scheme.space.enrichment.presheaf.map (homOfLE h).op) =
      universalChart j V (h.trans hW) := by
  apply Subtype.ext
  funext i
  change GP.scheme.space.enrichment.presheaf.map (homOfLE h).op
    ((BandSpace.openSectionsIso GP.scheme.space W).inv
      (BandAffineMaps.bandGlobalPull (universalProjection j hW) (coordinate j i))) = _
  rw [BandSpace.openSectionsIso_inv_naturality]
  have he := congrArg BandAffineMaps.bandGlobalPull (universalProjection_restrict j h hW)
  rw [BandAffineMaps.bandGlobalPull_comp] at he
  exact congrArg (fun f => (BandSpace.openSectionsIso GP.scheme.space V).inv (f (coordinate j i))) he
end PluckerBandFamilies
namespace PluckerBandFamilies
open Applications.Matroid.PluckerCharts
theorem universal_overlap (j k : Coordinate) (V : Opens GP.scheme.space.toMonoid)
    (hj : V ≤ universalOpen j) (hk : V ≤ universalOpen k) :
    ∃ hu : IsUnit ((universalChart j V hj).val k),
      (universalChart j V hj).rechart k hu = universalChart k V hk := by
  obtain ⟨hu, he⟩ := rechart_of_maps_agree
    (BandSpace.LocallyAffine.of_openImmersion (BandSpace.openInclusion GP.scheme.space V) GP.scheme.locallyAffine)
    j k (universalProjection j hj) (universalProjection k hk)
    (by rw [universalProjection_fac, universalProjection_fac])
  refine ⟨hu.map (BandSpace.openSectionsIso GP.scheme.space V).inv.toMonoidWithZeroHom, ?_⟩
  change ((affineTargetChartEquiv _ j (universalProjection j hj)).map
    (BandSpace.openSectionsIso GP.scheme.space V).inv).rechart k _ = _
  rw [← Chart.rechart_map (affineTargetChartEquiv _ j (universalProjection j hj)) k hu (BandSpace.openSectionsIso GP.scheme.space V).inv, he]
  rfl

theorem universal_overlap_unit (j k : Coordinate) (V : Opens GP.scheme.space.toMonoid)
    (hj : V ≤ universalOpen j) (hk : V ≤ universalOpen k) :
    IsUnit ((universalChart j V hj).val k) := (universal_overlap j k V hj hk).choose

theorem universal_rechart (j k : Coordinate) (V : Opens GP.scheme.space.toMonoid)
    (hj : V ≤ universalOpen j) (hk : V ≤ universalOpen k) :
    (universalChart j V hj).rechart k (universal_overlap_unit j k V hj hk) = universalChart k V hk :=
  (universal_overlap j k V hj hk).choose_spec

theorem universal_change (j k i : Coordinate) (V : Opens GP.scheme.space.toMonoid)
    (hj : V ≤ universalOpen j) (hk : V ≤ universalOpen k) :
    (universalChart j V hj).val i =
      (universalChart j V hj).val k * (universalChart k V hk).val i := by
  have he := congrArg (fun q : Chart k (GP.scheme.space.enrichment.obj V) => q.val i) (universal_rechart j k V hj hk)
  change (universalChart j V hj).val i * (↑(universal_overlap_unit j k V hj hk).unit⁻¹ : GP.scheme.space.enrichment.obj V) = _ at he
  rw [← he]
  symm
  calc
    _ = (universalChart j V hj).val i * ((universalChart j V hj).val k *
      (↑(universal_overlap_unit j k V hj hk).unit⁻¹ : GP.scheme.space.enrichment.obj V)) := by ac_rfl
    _ = _ := by rw [(universal_overlap_unit j k V hj hk).mul_val_inv, mul_one]

def universalIndexOpen (j : ULift.{u} Coordinate) := universalOpen j.down
theorem universalIndexCover (x : GP.scheme.space.toMonoid) : ∃ j, x ∈ universalIndexOpen j := by
  obtain ⟨j, hj⟩ := universalOpen_cover x
  exact ⟨ULift.up j, hj⟩

def universalCocycle : Cocycle GP.scheme.space.enrichment.sheaf (fun j : ULift.{u} Coordinate => universalOpen j.down) where
  transition j k V hj hk := (universal_overlap_unit j.down k.down V hj hk).unit
  transition_restrict j k {V W} h hj hk := by
    apply Units.ext
    change GP.scheme.space.enrichment.presheaf.map (homOfLE h).op ((universalChart j.down W hj).val k.down) =
      (universalChart j.down V (h.trans hj)).val k.down
    exact congrArg (fun q : Chart j.down (GP.scheme.space.enrichment.obj V) => q.val k.down) (universalChart_restrict j.down h hj)
  identity j V h := by
    apply Units.ext
    exact (universalChart j.down V h).property.1
  cocycle j k l V hj hk hl := by
    apply Units.ext
    exact (universal_change j.down k.down l.down V hj hk).symm

def universalLine : Line GP.scheme.space.enrichment.sheaf := universalCocycle.line universalIndexCover
end PluckerBandFamilies
namespace PluckerBandFamilies
open Applications.Matroid.PluckerCharts
def universalSection (i : Coordinate) : universalLine.Sections ⊤ :=
  ⟨fun j => (universalChart j.down (⊤ ⊓ universalOpen j.down) inf_le_right).val i, by
    intro j k V hV hj hk
    have h1 := congrArg (fun q : Chart j.down (GP.scheme.space.enrichment.obj V) => q.val i)
      (universalChart_restrict j.down (le_inf hV hj) inf_le_right)
    have h2 := congrArg (fun q : Chart k.down (GP.scheme.space.enrichment.obj V) => q.val i)
      (universalChart_restrict k.down (le_inf hV hk) inf_le_right)
    exact h1.trans ((universal_change j.down k.down i V hj hk).trans
      (congrArg (fun a : GP.scheme.space.enrichment.obj V => (universalChart j.down V hj).val k.down * a) h2.symm))⟩

theorem universalSection_coefficient (j i : Coordinate) (V : Opens GP.scheme.space.toMonoid)
    (h : V ≤ universalOpen j) :
    ((universalCocycle.frame (ULift.up j)).equiv V h).symm
      (universalLine.action.restrict (show V ≤ ⊤ from le_top) (universalSection i)) =
        (universalChart j V h).val i := by
  change Cocycle.res (O := GP.scheme.space.enrichment.sheaf) _ (Cocycle.res (O := GP.scheme.space.enrichment.sheaf) _ ((universalChart j (⊤ ⊓ universalOpen j) inf_le_right).val i)) = _
  rw [Cocycle.res_res]
  exact congrArg (fun q : Chart j (GP.scheme.space.enrichment.obj V) => q.val i)
    (universalChart_restrict j (le_inf le_top h) inf_le_right)

theorem universalSection_generates : universalLine.Generates universalSection := by
  intro x
  obtain ⟨j, hj⟩ := universalOpen_cover x
  refine ⟨j, universalOpen j, le_top, hj, universalCocycle.frame (ULift.up j), ?_⟩
  apply ((universalCocycle.frame (ULift.up j)).equiv (universalOpen j) le_rfl).symm.injective
  erw [Equiv.symm_apply_apply, universalSection_coefficient]
  exact (universalChart j (universalOpen j) le_rfl).property.1.symm

theorem universalSection_relation :
    (universalLine.tensor universalLine).Null (relation GP.scheme.space.enrichment.sheaf universalLine universalSection) := by
  intro x _
  obtain ⟨j, hj⟩ := universalOpen_cover x
  let e := universalLine.tensorFrameOnCover universalLine universalIndexOpen universalIndexCover
    universalCocycle.frame universalCocycle.frame (ULift.up j)
  refine ⟨universalOpen j, le_top, hj, e, ?_⟩
  have eq : ((relation GP.scheme.space.enrichment.sheaf universalLine universalSection).map
      ((universalLine.tensor universalLine).action.restrict (show universalOpen j ≤ ⊤ from le_top))).map
        (e.equiv (universalOpen j) le_rfl).symm = quadric (universalChart j (universalOpen j) le_rfl).val := by
    simp only [relation, Multiset.map_cons, Multiset.map_zero, Line.restrict_negative,
      Line.tensorPair_restrict]
    erw [Line.frame_negative]
    erw [Line.tensorFrameOnCover_pair, Line.tensorFrameOnCover_pair, Line.tensorFrameOnCover_pair]
    erw [universalSection_coefficient, universalSection_coefficient, universalSection_coefficient,
      universalSection_coefficient, universalSection_coefficient, universalSection_coefficient]
    rw [Band.negative_eq_mul]
    simp only [quadric]
    congr 2
    ac_rfl
  rw [eq]
  exact (universalChart j (universalOpen j) le_rfl).property.2

def universalFamily : Family GP.scheme.space.enrichment.sheaf where
  line := universalLine
  sections := universalSection
  generates := universalSection_generates
  relation_null := universalSection_relation
end PluckerBandFamilies
namespace PluckerBandFamilies
open Applications.Matroid.PluckerCharts
theorem universalProjection_chart (j : Coordinate) :
    universalProjection j (le_refl (universalOpen j)) = (BandSpace.openImageIso (geometryChart j)).inv := by
  apply (cancel_mono (geometryChart j)).mp
  rw [universalProjection_fac, BandSpace.openImageIso_inv_map]
  rfl

theorem universalChart_original_coordinate (j i : Coordinate) :
    (BandSpace.openImageIso (geometryChart j)).hom.toMap.app ⊤
      ((BandSpace.openSectionsIso GP.scheme.space (universalOpen j)).hom
        ((universalChart j (universalOpen j) le_rfl).val i)) =
          BandSheaf.constant ⊤ (coordinate j i) := by
  let E := BandSpace.openSectionsIso GP.scheme.space (universalOpen j)
  have hE (a : (BandSpace.openRestrict GP.scheme.space (universalOpen j)).enrichment.obj ⊤) : E.hom (E.inv a) = a :=
    congrArg (fun f : (BandSpace.openRestrict GP.scheme.space (universalOpen j)).enrichment.obj ⊤ ⟶
      (BandSpace.openRestrict GP.scheme.space (universalOpen j)).enrichment.obj ⊤ => f a) E.inv_hom_id
  change (BandSpace.openImageIso (geometryChart j)).hom.toMap.app ⊤
    (E.hom (E.inv (BandAffineMaps.bandGlobalPull (universalProjection j le_rfl) (coordinate j i)))) = _
  rw [hE, universalProjection_chart]
  exact congrArg (fun f : chartSpace j ⟶ chartSpace j =>
    (show (chartSpace j).enrichment.obj ⊤ from f.toMap.app ⊤ (BandSheaf.constant ⊤ (coordinate j i))))
      (BandSpace.openImageIso (geometryChart j)).hom_inv_id
end PluckerBandFamilies

namespace PluckerBandFamilies.Family
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (A : Family O)
omit GP in
theorem chartTuple_in_frame (j i : Coordinate) {V : Opens X} (h : V ≤ A.chartOpen j)
    (e : Frame A.line.action V)
    (he : e.equiv V le_rfl 1 = A.line.action.restrict (show V ≤ ⊤ from le_top) (A.sections j)) :
    O.1.map (homOfLE h).op (A.chartTuple j i) =
      (e.equiv V le_rfl).symm (A.line.action.restrict le_top (A.sections i)) := by
  rw [A.chartTuple_restrict]
  have hf : (𝟙 A.line : A.line ⟶ A.line).hom.app (op V)
      (((A.chartFrame j).restrict h).equiv V le_rfl 1) = e.equiv V le_rfl 1 := by
    change (A.chartFrame j).equiv V h 1 = e.equiv V le_rfl 1
    rw [A.chartFrame_one_restrict, he]
  exact (Line.frameCoefficient_map (𝟙 A.line) ((A.chartFrame j).restrict h) e hf _).symm
end PluckerBandFamilies.Family
namespace PluckerBandFamilies
theorem universalSection_frame_one (j : Coordinate) (V : Opens GP.scheme.space.toMonoid) (h : V ≤ universalOpen j) :
    (universalCocycle.frame (ULift.up j)).equiv V h 1 =
      universalLine.action.restrict (show V ≤ ⊤ from le_top) (universalSection j) := by
  apply ((universalCocycle.frame (ULift.up j)).equiv V h).symm.injective
  erw [Equiv.symm_apply_apply, universalSection_coefficient]
  exact (universalChart j V h).property.1.symm

theorem universalChart_native_coordinate (j i : Coordinate) (V : Opens GP.scheme.space.toMonoid)
    (h : V ≤ universalOpen j) :
    BandAffineMaps.bandGlobalPull (universalProjection j h) (coordinate j i) =
      (universalChart j (V.isOpenEmbedding.functor.obj ⊤)
        (show V.isOpenEmbedding.functor.obj ⊤ ≤ universalOpen j from by
          rintro _ ⟨x, _, rfl⟩; exact h x.property)).val i := by
  have hV : V.isOpenEmbedding.functor.obj ⊤ ≤ V := by
    rintro _ ⟨x, _, rfl⟩; exact x.property
  have he := congrArg (fun q : Chart j (GP.scheme.space.enrichment.obj (V.isOpenEmbedding.functor.obj ⊤)) => q.val i)
    (universalChart_restrict j hV h)
  have hc : (BandSpace.openSectionsIso GP.scheme.space V).hom ((universalChart j V h).val i) =
      BandAffineMaps.bandGlobalPull (universalProjection j h) (coordinate j i) := by
    exact congrArg (fun f : (BandSpace.openRestrict GP.scheme.space V).enrichment.obj ⊤ ⟶
      (BandSpace.openRestrict GP.scheme.space V).enrichment.obj ⊤ =>
        f (BandAffineMaps.bandGlobalPull (universalProjection j h) (coordinate j i)))
      (BandSpace.openSectionsIso GP.scheme.space V).inv_hom_id
  exact hc.symm.trans he

theorem universalOpen_le_frameLocus (j : Coordinate) : universalOpen j ≤ universalFamily.chartOpen j := by
  apply (universalLine.le_frameLocus_iff _ _).mpr
  exact ⟨universalCocycle.frame (ULift.up j), universalSection_frame_one j (universalOpen j) le_rfl⟩

theorem universal_classifier : universalFamily.classifier (S := geometryScheme) = 𝟙 GP.scheme.space := by
  have cover : iSup universalIndexOpen = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr (universalIndexCover x)
  apply BandSpace.openCover_hom_ext universalIndexOpen cover
  rintro ⟨j⟩
  change BandSpace.openInclusion GP.scheme.space (universalOpen j) ≫ universalFamily.classifier =
    BandSpace.openInclusion GP.scheme.space (universalOpen j) ≫ 𝟙 GP.scheme.space
  let hU := universalOpen_le_frameLocus j
  have hc : BandSpace.openRestrictionMap GP.scheme.space hU ≫
      universalFamily.classifierChart (S := geometryScheme) j = universalProjection j le_rfl := by
    apply BandAffineMaps.band_hom_ext
    apply (homEquiv j).injective
    apply Subtype.ext
    funext i
    change BandAffineMaps.bandGlobalPull (BandSpace.openRestrictionMap GP.scheme.space hU ≫
      universalFamily.classifierChart (S := geometryScheme) j) (coordinate j i) =
      BandAffineMaps.bandGlobalPull (universalProjection j le_rfl) (coordinate j i)
    erw [universalFamily.classifierChart_restrict_coordinate (S := geometryScheme) j i hU, universalChart_native_coordinate]
    have hV : (universalOpen j).isOpenEmbedding.functor.obj ⊤ ≤ universalOpen j := by
      rintro _ ⟨x, _, rfl⟩; exact x.property
    have he := universalFamily.chartTuple_in_frame j i (hV.trans hU)
      ((universalCocycle.frame (ULift.up j)).restrict hV)
      (universalSection_frame_one j _ hV)
    exact he.trans (universalSection_coefficient j i _ hV)
  calc
    _ = BandSpace.openRestrictionMap GP.scheme.space hU ≫
        (BandSpace.openInclusion GP.scheme.space (universalFamily.chartOpen j) ≫
          universalFamily.classifier (S := geometryScheme)) := by
      rw [← Category.assoc, BandSpace.openRestrictionMap_fac]
    _ = BandSpace.openRestrictionMap GP.scheme.space hU ≫
        (universalFamily.classifierChart (S := geometryScheme) j ≫ geometryChart j) := by
      erw [universalFamily.classifier_chart (S := geometryScheme) j]
    _ = universalProjection j le_rfl ≫ geometryChart j := by rw [← Category.assoc, hc]
    _ = _ := by rw [universalProjection_fac, Category.comp_id]
end PluckerBandFamilies


namespace PluckerBandFamilies
open Applications.Matroid.PluckerCharts BandLine
variable {X : BandSpace.Space.{u}} (g : X ⟶ GP.scheme.space) (j i : Coordinate)
    {V : Opens X.toMonoid} (h : V ≤ (ScalarMap.ofSpaceMap g).pre (universalOpen j))
    (k : BandSpace.openRestrict X V ⟶ BandSpace.openRestrict GP.scheme.space (universalOpen j))
    (hk : BandSpace.openInclusion X V ≫ g = k ≫ BandSpace.openInclusion GP.scheme.space (universalOpen j))
include hk in
theorem universal_pull_coordinate :
    (BandSpace.openSectionsIso X V).hom
      ((ScalarMap.ofSpaceMap g).app h ((universalChart j (universalOpen j) le_rfl).val i)) =
      BandAffineMaps.bandGlobalPull (k ≫ universalProjection j le_rfl) (coordinate j i) := by
  rw [BandSpace.openSections_map_square g h k hk, BandAffineMaps.bandGlobalPull_comp]
  apply congrArg (k.toMap.app ⊤)
  exact congrArg (fun f : (BandSpace.openRestrict GP.scheme.space (universalOpen j)).enrichment.obj ⊤ ⟶
    (BandSpace.openRestrict GP.scheme.space (universalOpen j)).enrichment.obj ⊤ =>
      f (BandAffineMaps.bandGlobalPull (universalProjection j le_rfl) (coordinate j i)))
    (BandSpace.openSectionsIso GP.scheme.space (universalOpen j)).inv_hom_id
end PluckerBandFamilies
namespace PluckerBandFamilies
open Applications.Matroid.PluckerCharts BandLine
variable {X : BandSpace.Space.{u}} (g : X ⟶ GP.scheme.space) (j i : Coordinate)
    {V : Opens X.toMonoid} (h : V ≤ (ScalarMap.ofSpaceMap g).pre (universalOpen j))
    (k : BandSpace.openRestrict X V ⟶ BandSpace.openRestrict GP.scheme.space (universalOpen j))
    (hk : BandSpace.openInclusion X V ≫ g = k ≫ BandSpace.openInclusion GP.scheme.space (universalOpen j))
include hk in
theorem universal_pull_section_coordinate :
    (BandSpace.openSectionsIso X V).hom
      (((universalCocycle.pullbackFrame (ScalarMap.ofSpaceMap g) universalIndexCover (ULift.up j)).equiv V h).symm
        ((universalFamily.pullback (ScalarMap.ofSpaceMap g)).line.action.restrict le_top
          ((universalFamily.pullback (ScalarMap.ofSpaceMap g)).sections i))) =
      BandAffineMaps.bandGlobalPull (k ≫ universalProjection j le_rfl) (coordinate j i) := by
  have he := universalCocycle.pullbackFrame_global_section (ScalarMap.ofSpaceMap g)
    universalIndexCover (ULift.up j) (universalSection i) V h
  change ((universalCocycle.pullbackFrame (ScalarMap.ofSpaceMap g) universalIndexCover (ULift.up j)).equiv V h).symm
    ((universalFamily.pullback (ScalarMap.ofSpaceMap g)).line.action.restrict le_top
      ((universalFamily.pullback (ScalarMap.ofSpaceMap g)).sections i)) = _ at he
  rw [he]
  change (BandSpace.openSectionsIso X V).hom
    ((ScalarMap.ofSpaceMap g).app h
      (((universalCocycle.frame (ULift.up j)).equiv (universalOpen j) le_rfl).symm
        (universalLine.action.restrict le_top (universalSection i)))) = _
  rw [universalSection_coefficient]
  exact universal_pull_coordinate g j i h k hk
end PluckerBandFamilies
namespace PluckerBandFamilies.Family
open Applications.Matroid.PluckerCharts BandLine
variable {S : BandSpace.Scheme.{u}} (A : Family S.space.enrichment.sheaf)
theorem chartOpen_le_classifier_pre (j : Coordinate) :
    A.chartOpen j ≤ (ScalarMap.ofSpaceMap A.classifier).pre (universalOpen j) := by
  intro x hx
  have he := congrArg (fun f : BandSpace.openRestrict S.space (A.chartOpen j) ⟶ GP.scheme.space =>
    f.hom.hom.base ⟨x, hx⟩) (A.classifier_chart j)
  exact ⟨(A.classifierChart j).hom.hom.base ⟨x, hx⟩, he.symm⟩
def classifierChartImage (j : Coordinate) :
    BandSpace.openRestrict S.space (A.chartOpen j) ⟶ BandSpace.openRestrict GP.scheme.space (universalOpen j) :=
  A.classifierChart j ≫ (BandSpace.openImageIso (geometryChart j)).hom
theorem classifierChartImage_fac (j : Coordinate) :
    BandSpace.openInclusion S.space (A.chartOpen j) ≫ A.classifier =
      A.classifierChartImage j ≫ BandSpace.openInclusion GP.scheme.space (universalOpen j) := by
  exact (A.classifier_chart j).trans ((congrArg (fun m => A.classifierChart j ≫ m)
    (BandSpace.openImageIso_hom_inclusion (geometryChart j))).symm.trans
      (Category.assoc _ _ _).symm)

def universalPullFrame (j : Coordinate) :
    Frame (universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier)).line.action (A.chartOpen j) :=
  (universalCocycle.pullbackFrame (ScalarMap.ofSpaceMap A.classifier) universalIndexCover (ULift.up j)).restrict
    (A.chartOpen_le_classifier_pre j)

theorem universalPullFrame_coordinate (j i : Coordinate) :
    ((A.universalPullFrame j).equiv (A.chartOpen j) le_rfl).symm
      ((universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier)).line.action.restrict le_top
        ((universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier)).sections i)) = A.chartTuple j i := by
  let E := BandSpace.openSectionsIso S.space (A.chartOpen j)
  have hinj : Function.Injective E.hom := by
    intro x y hxy
    have h := congrArg E.inv hxy
    have hc (a : S.space.enrichment.obj (A.chartOpen j)) : E.inv (E.hom a) = a :=
      congrArg (fun m : S.space.enrichment.obj (A.chartOpen j) ⟶ S.space.enrichment.obj (A.chartOpen j) => m a) E.hom_inv_id
    exact (hc x).symm.trans (h.trans (hc y))
  apply hinj
  have he := universal_pull_section_coordinate A.classifier j i (A.chartOpen_le_classifier_pre j)
    (A.classifierChartImage j) (A.classifierChartImage_fac j)
  have hk : A.classifierChartImage j ≫ universalProjection j le_rfl = A.classifierChart j := by
    rw [classifierChartImage, universalProjection_chart, Category.assoc,
      (BandSpace.openImageIso (geometryChart j)).hom_inv_id, Category.comp_id]
  rw [hk, A.classifierChart_coordinate] at he
  exact he
end PluckerBandFamilies.Family

namespace PluckerBandFamilies.Family
open Applications.Matroid.PluckerCharts BandLine
variable {S : BandSpace.Scheme.{u}} (A : Family S.space.enrichment.sheaf)
def universalLocalMap (j : Coordinate) :
    LocalHom A.line.action (universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier)).line.action (A.chartOpen j) :=
  (A.chartFrame j).localMap (A.universalPullFrame j)
theorem universalLocalMap_section (j i : Coordinate) {V : Opens S.space.toMonoid} (h : V ≤ A.chartOpen j) :
    (A.universalLocalMap j).app V h (A.line.action.restrict le_top (A.sections i)) =
      (universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier)).line.action.restrict le_top
        ((universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier)).sections i) := by
  apply ((A.universalPullFrame j).equiv V h).symm.injective
  change ((A.universalPullFrame j).equiv V h).symm
    ((A.universalPullFrame j).equiv V h (((A.chartFrame j).equiv V h).symm _)) = _
  rw [Equiv.symm_apply_apply, ← A.chartTuple_restrict]
  have he := (A.universalPullFrame j).symm_naturality h le_rfl
    ((universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier)).line.action.restrict le_top
      ((universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier)).sections i))
  rw [Action.restrict_restrict, A.universalPullFrame_coordinate] at he
  exact he.symm
end PluckerBandFamilies.Family
namespace PluckerBandFamilies.Family
open Applications.Matroid.PluckerCharts BandLine
variable {S : BandSpace.Scheme.{u}} (A : Family S.space.enrichment.sheaf)
theorem universalLocalMap_compatible : LocalHom.Compatible (fun j : ULift.{u} Coordinate => A.universalLocalMap j.down) := by
  rintro ⟨j⟩ ⟨k⟩ V hj hk x
  let e := A.chartFrame j
  have hx : x = A.line.action.smul V ((e.equiv V hj).symm x)
      (A.line.action.restrict le_top (A.sections j)) := by
    rw [← A.chartFrame_one_restrict j hj]
    exact ((e.equiv V hj).apply_symm_apply x).symm.trans
      (by rw [← e.map_smul, mul_one])
  rw [hx, (A.universalLocalMap j).map_smul, (A.universalLocalMap k).map_smul,
    A.universalLocalMap_section, A.universalLocalMap_section]

def universalRecoveryHom : A ⟶ universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier) where
  linear := LocalHom.glue (fun j : ULift.{u} Coordinate => A.universalLocalMap j.down) A.universalLocalMap_compatible
    A.chartIndexCover
  section_eq i := by
    let B := universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier)
    apply B.line.action.sheaf.eq_of_locally_eq' A.chartOpen ⊤
      (fun _ => homOfLE le_top) (by intro x _; exact Opens.mem_iSup.mpr (A.chartOpen_cover x))
    intro j
    change B.line.action.restrict le_top
      ((LocalHom.glue (fun j : ULift.{u} Coordinate => A.universalLocalMap j.down) A.universalLocalMap_compatible _).hom.app (op ⊤) (A.sections i)) = _
    rw [← Action.Hom.naturality, LocalHom.glue_local _ _ _ (ULift.up j) _ le_rfl]
    exact A.universalLocalMap_section j i le_rfl

def universalRecoveryIso : A ≅ universalFamily.pullback (ScalarMap.ofSpaceMap A.classifier) :=
  asIso A.universalRecoveryHom
end PluckerBandFamilies.Family


namespace PluckerBandFamilies
variable {S : BandSpace.Scheme.{u}} (g : S.space ⟶ GP.scheme.space)
def pullUniversalOpen (j : Coordinate) : Opens S.space.toMonoid :=
  (ScalarMap.ofSpaceMap g).pre (universalOpen j)
def pullUniversalImage (j : Coordinate) :
    BandSpace.openRestrict S.space (pullUniversalOpen g j) ⟶
      BandSpace.openRestrict GP.scheme.space (universalOpen j) :=
  BandSpace.liftOpen (BandSpace.openInclusion GP.scheme.space (universalOpen j))
    (BandSpace.openInclusion S.space (pullUniversalOpen g j) ≫ g) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨g.hom.hom.base x.val, x.property⟩, rfl⟩)
theorem pullUniversalImage_fac (j : Coordinate) :
    BandSpace.openInclusion S.space (pullUniversalOpen g j) ≫ g =
      pullUniversalImage g j ≫ BandSpace.openInclusion GP.scheme.space (universalOpen j) :=
  (BandSpace.liftOpen_fac _ _ _).symm

def pullUniversalFrame (j : Coordinate) :
    Frame (universalFamily.pullback (ScalarMap.ofSpaceMap g)).line.action (pullUniversalOpen g j) :=
  universalCocycle.pullbackFrame (ScalarMap.ofSpaceMap g) universalIndexCover (ULift.up j)

theorem pullUniversalFrame_one (j : Coordinate) :
    (pullUniversalFrame g j).equiv (pullUniversalOpen g j) le_rfl 1 =
      (universalFamily.pullback (ScalarMap.ofSpaceMap g)).line.action.restrict le_top
        ((universalFamily.pullback (ScalarMap.ofSpaceMap g)).sections j) := by
  apply ((pullUniversalFrame g j).equiv (pullUniversalOpen g j) le_rfl).symm.injective
  rw [Equiv.symm_apply_apply]
  have he := universalCocycle.pullbackFrame_global_section (ScalarMap.ofSpaceMap g)
    universalIndexCover (ULift.up j) (universalSection j) (pullUniversalOpen g j) le_rfl
  change _ = (ScalarMap.ofSpaceMap g).app le_rfl
    (((universalCocycle.frame (ULift.up j)).equiv (universalOpen j) le_rfl).symm
      (universalLine.action.restrict le_top (universalSection j))) at he
  rw [universalSection_coefficient, (universalChart j (universalOpen j) le_rfl).property.1,
    map_one] at he
  exact he.symm

theorem pullUniversalOpen_le_frameLocus (j : Coordinate) :
    pullUniversalOpen g j ≤ (universalFamily.pullback (ScalarMap.ofSpaceMap g)).chartOpen j := by
  apply ((universalFamily.pullback (ScalarMap.ofSpaceMap g)).line.le_frameLocus_iff _ _).mpr
  exact ⟨pullUniversalFrame g j, pullUniversalFrame_one g j⟩
end PluckerBandFamilies
namespace PluckerBandFamilies
variable {S : BandSpace.Scheme.{u}} (g : S.space ⟶ GP.scheme.space)
theorem pullback_classifier :
    (universalFamily.pullback (ScalarMap.ofSpaceMap g)).classifier (S := S) = g := by
  let B := universalFamily.pullback (ScalarMap.ofSpaceMap g)
  have cover : iSup (fun j : ULift.{u} Coordinate => pullUniversalOpen g j.down) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨j, hj⟩ := universalOpen_cover (g.hom.hom.base x)
    exact Opens.mem_iSup.mpr ⟨ULift.up j, hj⟩
  apply BandSpace.openCover_hom_ext (fun j : ULift.{u} Coordinate => pullUniversalOpen g j.down) cover
  rintro ⟨j⟩
  let hU := pullUniversalOpen_le_frameLocus g j
  have hc : BandSpace.openRestrictionMap S.space hU ≫ B.classifierChart (S := S) j =
      pullUniversalImage g j ≫ universalProjection j le_rfl := by
    apply BandAffineMaps.band_hom_ext
    apply (homEquiv j).injective
    apply Subtype.ext
    funext i
    change BandAffineMaps.bandGlobalPull (BandSpace.openRestrictionMap S.space hU ≫
      B.classifierChart (S := S) j) (coordinate j i) =
      BandAffineMaps.bandGlobalPull (pullUniversalImage g j ≫ universalProjection j le_rfl) (coordinate j i)
    rw [B.classifierChart_restrict_coordinate]
    have he := universal_pull_section_coordinate g j i le_rfl
      (pullUniversalImage g j) (pullUniversalImage_fac g j)
    refine Eq.trans ?_ he
    have ht := B.chartTuple_in_frame j i hU (pullUniversalFrame g j) (pullUniversalFrame_one g j)
    change S.space.enrichment.presheaf.map _ (B.chartTuple j i) =
      (BandSpace.openSectionsIso S.space (pullUniversalOpen g j)).hom
        (((pullUniversalFrame g j).equiv (pullUniversalOpen g j) le_rfl).symm
          (B.line.action.restrict le_top (B.sections i)))
    rw [← ht]
    change S.space.enrichment.presheaf.map _ (B.chartTuple j i) =
      (S.space.enrichment.presheaf.map _ ≫ S.space.enrichment.presheaf.map _) (B.chartTuple j i)
    rw [← S.space.enrichment.presheaf.map_comp]
    rfl
  calc
    _ = BandSpace.openRestrictionMap S.space hU ≫
        (BandSpace.openInclusion S.space (B.chartOpen j) ≫ B.classifier (S := S)) := by
      rw [← Category.assoc, BandSpace.openRestrictionMap_fac]
    _ = BandSpace.openRestrictionMap S.space hU ≫ (B.classifierChart (S := S) j ≫ geometryChart j) := by
      rw [B.classifier_chart]
    _ = (pullUniversalImage g j ≫ universalProjection j le_rfl) ≫ geometryChart j := by
      rw [← Category.assoc, hc]
    _ = _ := by rw [Category.assoc, universalProjection_fac, ← pullUniversalImage_fac]
end PluckerBandFamilies
namespace PluckerBandFamilies
def classificationEquiv (S : BandSpace.Scheme.{u}) :
    IsomorphismClass S.space.enrichment.sheaf ≃ (S.space ⟶ GP.scheme.space) where
  toFun := classifyingMap S
  invFun g := Quotient.mk _ (universalFamily.pullback (ScalarMap.ofSpaceMap g))
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro A
    exact Quotient.sound ⟨(A.universalRecoveryIso (S := S)).symm⟩
  right_inv g := pullback_classifier g
end PluckerBandFamilies
namespace PluckerBandFamilies.Family
variable {S T : BandSpace.Scheme.{u}} (A : Family T.space.enrichment.sheaf) (f : S.space ⟶ T.space)
theorem classifier_naturality :
    (A.pullback (ScalarMap.ofSpaceMap f)).classifier (S := S) = f ≫ A.classifier (S := T) := by
  let e := ((pullbackFunctor (ScalarMap.ofSpaceMap f)).mapIso (A.universalRecoveryIso (S := T))) ≪≫
    universalFamily.pullbackComposition (ScalarMap.ofSpaceMap (A.classifier (S := T))) (ScalarMap.ofSpaceMap f)
  have h := e.hom.classifier_eq (S := S)
  change (A.pullback (ScalarMap.ofSpaceMap f)).classifier (S := S) =
    (universalFamily.pullback (ScalarMap.ofSpaceMap (f ≫ A.classifier (S := T)))).classifier (S := S) at h
  exact h.trans (pullback_classifier (f ≫ A.classifier (S := T)))
end PluckerBandFamilies.Family
namespace PluckerBandFamilies
variable {S T : BandSpace.Scheme.{u}} (f : S.space ⟶ T.space)
theorem classificationEquiv_naturality (q : IsomorphismClass T.space.enrichment.sheaf) :
    classificationEquiv S (pullbackClasses (ScalarMap.ofSpaceMap f) q) = f ≫ classificationEquiv T q := by
  refine Quotient.inductionOn q ?_
  intro A
  exact A.classifier_naturality f
end PluckerBandFamilies

namespace PluckerBandFamilies.Family
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} [IsEmpty X]
def emptyHom (A B : Family O) : A ⟶ B where
  linear := Line.zeroHom A.line B.line
  section_eq _ := (B.line.action.sections_subsingleton_of_isEmpty ⊤).elim _ _
def emptyIso (A B : Family O) : A ≅ B := asIso (emptyHom A B)
end PluckerBandFamilies.Family
namespace PluckerBandFamilies
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} [IsEmpty X]
omit GP in
theorem classes_subsingleton_of_isEmpty : Subsingleton (IsomorphismClass O) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b ?_⟩
  intro A B
  exact Quotient.sound ⟨A.emptyIso B⟩
end PluckerBandFamilies
namespace PluckerBandFamilies
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X) [IsEmpty X]
abbrev emptyClassification : Unique (IsomorphismClass O) where
  default := Quotient.mk _ (emptyFamily (Line.free O) (fun _ => (Line.free O).action.zero ⊤))
  uniq _ := classes_subsingleton_of_isEmpty.elim _ _
end PluckerBandFamilies

namespace PluckerBandFamilies

def familyClasses : BandSpace.Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj S := IsomorphismClass S.unop.space.enrichment.sheaf
  map f := TypeCat.ofHom (pullbackClasses (ScalarMap.ofSpaceMap f.unop))
  map_id S := by
    ext q
    refine Quotient.inductionOn q ?_
    intro A
    exact Quotient.sound ⟨A.pullbackIdentity⟩
  map_comp f g := by
    ext q
    refine Quotient.inductionOn q ?_
    intro A
    exact Quotient.sound ⟨(A.pullbackComposition (ScalarMap.ofSpaceMap f.unop)
      (ScalarMap.ofSpaceMap g.unop)).symm⟩
end PluckerBandFamilies
namespace PluckerBandFamilies
open Applications.Matroid.PluckerCharts
def classificationNatIso : familyClasses.{u} ≅ uliftYoneda.{u+1}.obj geometryScheme :=
  NatIso.ofComponents (fun S => ((classificationEquiv S.unop).trans Equiv.ulift.symm).toIso)
    (by
      intro S T f
      ext q
      exact congrArg ULift.up (classificationEquiv_naturality f.unop q))
end PluckerBandFamilies


end GeometryFamilies

namespace PluckerBandFamilies
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
def PrimitiveTuple (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] :=
  {q : Coordinate → B // (∃ j, IsUnit (q j)) ∧ IsNull (quadric q)}
namespace Family
variable (A : Family O)
def frameTuple (e : Frame A.line.action ⊤) : Coordinate → O.1.obj (op ⊤) :=
  fun i => (e.equiv ⊤ le_rfl).symm (A.sections i)
end Family
end PluckerBandFamilies

namespace PluckerBandFamilies
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
theorem relation_map {L M : Line O} (f : L ⟶ M) (s : Coordinate → L.Sections ⊤) :
    (relation O L s).map ((L.tensorMap L f f).hom.app (op ⊤)) =
      relation O M (fun i => f.hom.app (op ⊤) (s i)) := by
  simp only [relation, Multiset.map_cons, Multiset.map_zero, Line.map_negative, Line.tensorMap_pair]
namespace Family
variable (A : Family O)
theorem frameTuple_null (e : Frame A.line.action ⊤) : IsNull (quadric (A.frameTuple e)) := by
  have hn := Line.map_null (A.line.tensorMap A.line (A.line.globalFrameInv e)
    (A.line.globalFrameInv e)) A.relation_null
  rw [relation_map] at hn
  exact (free_relation_iff (A.frameTuple e)).mp hn
end Family
end PluckerBandFamilies
namespace PluckerBandFamilies.PrimitiveTuple
variable {B C : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
    [CommMonoidWithZero C] [NullRelation C] [Band C]
def map (q : PrimitiveTuple B) (f : Applications.Matroid.Coefficients.Hom B C) : PrimitiveTuple C :=
  ⟨fun i => f (q.val i), by
    obtain ⟨j, hj⟩ := q.property.1
    exact ⟨⟨j, hj.map f.toMonoidWithZeroHom.toMonoidHom⟩, by
      rw [← quadric_map]; exact f.map_null q.property.2⟩⟩
end PluckerBandFamilies.PrimitiveTuple
namespace PluckerBandFamilies
variable (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] [Nontrivial B]
def primitiveFamily (q : PrimitiveTuple B) : Family (BandSpace.affineEnrichment B).sheaf where
  line := Line.free (BandSpace.affineEnrichment B).sheaf
  sections := constantSections B q.val
  generates := by
    apply (Line.affine_generates_iff B _ _).mpr
    obtain ⟨j, hj⟩ := q.property.1
    refine ⟨j, ((Line.free _).isFrameSection_iff_unit (regularFrame _ ⊤) _).mpr ?_⟩
    exact hj.map (BandSheaf.constant (B := B) ⊤).toMonoidWithZeroHom.toMonoidHom
  relation_null := (affine_relation_iff B q.val).mpr q.property.2
namespace Family
variable (A : Family (BandSpace.affineEnrichment B).sheaf)
def framePrimitive (e : Frame A.line.action ⊤) :
    PrimitiveTuple ((BandSpace.affineEnrichment B).obj ⊤) :=
  ⟨A.frameTuple e, by
    obtain ⟨j, hj⟩ := (A.line.affine_generates_iff B A.sections).mp A.generates
    exact ⟨⟨j, (A.line.isFrameSection_iff_unit e (A.sections j)).mp hj⟩, A.frameTuple_null e⟩⟩
def affineTuple (e : Frame A.line.action ⊤) : PrimitiveTuple B :=
  (A.framePrimitive B e).map (BandScheme.globalIso B).hom
end Family
end PluckerBandFamilies
namespace PluckerBandFamilies.Family
variable (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] [Nontrivial B]
    (A : Family (BandSpace.affineEnrichment B).sheaf)
def affineFrameRecoveryHom (e : Frame A.line.action ⊤) : primitiveFamily B (A.affineTuple B e) ⟶ A where
  linear := A.line.globalFrameMap e
  section_eq i := by
    change e.equiv ⊤ le_rfl (BandSheaf.constant ⊤
      ((BandScheme.globalIso B).hom ((e.equiv ⊤ le_rfl).symm (A.sections i)))) = A.sections i
    rw [BandScheme.globalIso_apply]
    change e.equiv ⊤ le_rfl (PointedMonoidSheaf.sectionOf B ⊤
      (PointedMonoidSheaf.globalEquiv B ((e.equiv ⊤ le_rfl).symm (A.sections i)))) = _
    rw [PointedMonoidSheaf.sectionOf_globalEquiv, Equiv.apply_symm_apply]
def affineFrameRecoveryIso (e : Frame A.line.action ⊤) : primitiveFamily B (A.affineTuple B e) ≅ A :=
  asIso (A.affineFrameRecoveryHom B e)
end PluckerBandFamilies.Family
namespace PluckerBandFamilies.PrimitiveTuple
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
def CommonUnit (p q : PrimitiveTuple B) : Prop := ∃ a : Bˣ, ∀ i, q.val i = (a : B) * p.val i
end PluckerBandFamilies.PrimitiveTuple
namespace PluckerBandFamilies
variable (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] [Nontrivial B]
theorem primitive_commonUnit_of_iso {p q : PrimitiveTuple B} (e : primitiveFamily B p ≅ primitiveFamily B q) :
    p.CommonUnit q := by
  let O := (BandSpace.affineEnrichment B).sheaf
  let F : Line.free O ≅ Line.free O := (Family.LineIso.ofIso e).lineIso
  have hu := Frame.transition_isUnit (regularFrame O ⊤)
    ((regularFrame O ⊤).mapIso (Line.actionFunctor.mapIso F)) ⊤ le_rfl
  change IsUnit (show O.1.obj (op ⊤) from F.hom.hom.app (op ⊤) (1 : O.1.obj (op ⊤))) at hu
  have hb := hu.map (BandScheme.globalIso B).hom.toMonoidWithZeroHom.toMonoidHom
  obtain ⟨a, ha⟩ := hb
  refine ⟨a, fun i => ?_⟩
  have he := congrArg (BandScheme.globalIso B).hom (e.hom.section_eq i)
  have hm := RegularMap.apply_eq (regularComponent F.hom ⊤) (constantSections B p.val i)
  change e.hom.linear.hom.app (op ⊤) (constantSections B p.val i) =
    (show O.1.obj (op ⊤) from constantSections B p.val i) * (show O.1.obj (op ⊤) from F.hom.hom.app (op ⊤) (1 : O.1.obj (op ⊤))) at hm
  change (BandScheme.globalIso B).hom (e.hom.linear.hom.app (op ⊤) (constantSections B p.val i)) =
    (BandScheme.globalIso B).hom (constantSections B q.val i) at he
  rw [hm, map_mul] at he
  erw [← ha] at he
  have hconst (b : B) : (BandScheme.globalIso B).hom (BandSheaf.constant ⊤ b) = b := by
    rw [BandScheme.globalIso_apply]
    exact PointedMonoidSheaf.globalEquiv_sectionOf B b
  change (BandScheme.globalIso B).hom (BandSheaf.constant ⊤ (p.val i)) * (a : B) =
    (BandScheme.globalIso B).hom (BandSheaf.constant ⊤ (q.val i)) at he
  rw [hconst, hconst] at he
  exact he.symm.trans (mul_comm _ _)

def primitiveCommonUnitHom {p q : PrimitiveTuple B} (a : Bˣ)
    (ha : ∀ i, q.val i = (a : B) * p.val i) : primitiveFamily B p ⟶ primitiveFamily B q where
  linear := (Line.free (BandSpace.affineEnrichment B).sheaf).scalar (BandSheaf.constant ⊤ (a : B))
  section_eq i := by
    change ((regular (BandSpace.affineEnrichment B).sheaf).scalar (BandSheaf.constant ⊤ (a : B))).hom.app (op ⊤)
      (BandSheaf.constant ⊤ (p.val i)) = BandSheaf.constant ⊤ (q.val i)
    rw [Action.scalar_top]
    change BandSheaf.constant ⊤ (a : B) * BandSheaf.constant ⊤ (p.val i) = _
    rw [← map_mul, ← ha]

theorem primitive_iso_iff_commonUnit (p q : PrimitiveTuple B) :
    Nonempty (primitiveFamily B p ≅ primitiveFamily B q) ↔ p.CommonUnit q := by
  constructor
  · rintro ⟨e⟩; exact primitive_commonUnit_of_iso B e
  · rintro ⟨a, ha⟩; exact ⟨asIso (primitiveCommonUnitHom B a ha)⟩
end PluckerBandFamilies
namespace PluckerBandFamilies.PrimitiveTuple
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
def commonUnitSetoid : Setoid (PrimitiveTuple B) where
  r := CommonUnit
  iseqv := {
    refl p := ⟨1, fun i => (one_mul (p.val i)).symm⟩
    symm := by
      rintro p q ⟨a, ha⟩
      refine ⟨a⁻¹, fun i => ?_⟩
      rw [ha, ← mul_assoc, Units.inv_mul, one_mul]
    trans := by
      rintro p q r ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨b * a, fun i => ?_⟩
      rw [hb, ha, Units.val_mul, mul_assoc] }
end PluckerBandFamilies.PrimitiveTuple
namespace PluckerBandFamilies
variable (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B]
def PrimitiveClass := Quotient (PrimitiveTuple.commonUnitSetoid (B := B))
variable [Nontrivial B]
def primitiveClassesToFamilies : PrimitiveClass B → IsomorphismClass (BandSpace.affineEnrichment B).sheaf :=
  Quotient.map (primitiveFamily B) (fun p q h => (primitive_iso_iff_commonUnit B p q).mpr h)
theorem primitiveClassesToFamilies_bijective : Function.Bijective (primitiveClassesToFamilies B) := by
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro a b h
    exact Quotient.sound ((primitive_iso_iff_commonUnit B a b).mp (Quotient.exact h))
  · intro q
    refine Quotient.inductionOn q ?_
    intro A
    obtain ⟨e⟩ := Line.affine_frame B A.line
    exact ⟨Quotient.mk _ (A.affineTuple B e), Quotient.sound ⟨A.affineFrameRecoveryIso B e⟩⟩
def affineClassificationEquiv : PrimitiveClass B ≃ IsomorphismClass (BandSpace.affineEnrichment B).sheaf :=
  Equiv.ofBijective (primitiveClassesToFamilies B) (primitiveClassesToFamilies_bijective B)
end PluckerBandFamilies


namespace PluckerBandFamilies.PrimitiveTuple
variable {B C : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
    [CommMonoidWithZero C] [NullRelation C] [Band C]
theorem commonUnit_map {p q : PrimitiveTuple B} (h : p.CommonUnit q)
    (f : Applications.Matroid.Coefficients.Hom B C) : (p.map f).CommonUnit (q.map f) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨Units.map f.toMonoidWithZeroHom.toMonoidHom a, fun i => ?_⟩
  change f (q.val i) = f a * f (p.val i)
  rw [ha, map_mul]
end PluckerBandFamilies.PrimitiveTuple
namespace PluckerBandFamilies
variable {B C : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
    [CommMonoidWithZero C] [NullRelation C] [Band C]
def PrimitiveClass.map (f : Applications.Matroid.Coefficients.Hom B C) : PrimitiveClass B → PrimitiveClass C :=
  Quotient.map (fun q => q.map f) (fun _ _ h => PrimitiveTuple.commonUnit_map h f)
variable [Nontrivial B] [Nontrivial C]
def primitiveFamilyBaseChange (q : PrimitiveTuple B) (f : Applications.Matroid.Coefficients.Hom B C) :
    (primitiveFamily B q).pullback (ScalarMap.ofSpaceMap (BandScheme.specMap f)) ≅
      primitiveFamily C (q.map f) :=
  Family.LineIso.toIso {
    lineIso := Line.pullbackFree (ScalarMap.ofSpaceMap (BandScheme.specMap f))
    section_eq i := by
      change (Line.pullbackFree (ScalarMap.ofSpaceMap (BandScheme.specMap f))).hom.hom.app (op ⊤)
        ((Line.free (BandSpace.affineEnrichment B).sheaf).pullbackSection
          (ScalarMap.ofSpaceMap (BandScheme.specMap f)) ⊤ (BandSheaf.constant ⊤ (q.val i))) = _
      refine (Line.pullbackFree_section (ScalarMap.ofSpaceMap (BandScheme.specMap f)) ⊤ (BandSheaf.constant ⊤ (q.val i))).trans ?_
      rw [ScalarMap.app_self]
      exact PointedMonoidSheaf.sectionMap_sectionOf f.toMonoidWithZeroHom ⊤ (q.val i) }
theorem affineClassificationEquiv_naturality (f : Applications.Matroid.Coefficients.Hom B C)
    (q : PrimitiveClass B) :
    affineClassificationEquiv C (q.map f) =
      pullbackClasses (ScalarMap.ofSpaceMap (BandScheme.specMap f)) (affineClassificationEquiv B q) := by
  refine Quotient.inductionOn q ?_
  intro p
  exact Quotient.sound ⟨(primitiveFamilyBaseChange p f).symm⟩
end PluckerBandFamilies

namespace PluckerBandFamilies
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
def chartPrimitive {j : Coordinate} (q : Chart j B) : PrimitiveTuple B :=
  ⟨q.val, ⟨j, by rw [q.property.1]; exact isUnit_one⟩, q.property.2⟩
variable [Nontrivial B]
theorem chartFamily_iso_iff {j : Coordinate} (q r : Chart j B) :
    Nonempty (affineFamily B q.val j q.property.1 q.property.2 ≅
      affineFamily B r.val j r.property.1 r.property.2) ↔ q = r := by
  constructor
  · rintro ⟨e⟩
    have h : (chartPrimitive q).CommonUnit (chartPrimitive r) := primitive_commonUnit_of_iso B e
    obtain ⟨a, ha⟩ := h
    have hj := ha j
    change r.val j = (a : B) * q.val j at hj
    rw [r.property.1, q.property.1, mul_one] at hj
    apply Subtype.ext
    funext i
    change q.val i = r.val i
    exact (show q.val i = (a : B) * q.val i from by rw [← hj, one_mul]).trans (ha i).symm
  · rintro rfl; exact ⟨Iso.refl _⟩
end PluckerBandFamilies
namespace PluckerBandFamilies
variable {k : Type u} [Field k]
theorem chartFamily_iso_iff_subspace {j : Coordinate} (q r : Chart j k) :
    Nonempty (affineFamily k q.val j q.property.1 q.property.2 ≅
      affineFamily k r.val j r.property.1 r.property.2) ↔ FieldChart.subspace q = FieldChart.subspace r := by
  rw [chartFamily_iso_iff]
  exact ⟨congrArg FieldChart.subspace, fun h => FieldChart.subspace_injective j h⟩
theorem chartFamily_iso_iff_krasner {j : Coordinate} (q r : Chart j Krasner) :
    Nonempty (affineFamily Krasner q.val j q.property.1 q.property.2 ≅
      affineFamily Krasner r.val j r.property.1 r.property.2) ↔
      Applications.Matroid.StrongCoefficientMatroid.native (FieldChart.projective q) =
        Applications.Matroid.StrongCoefficientMatroid.native (FieldChart.projective r) := by
  rw [chartFamily_iso_iff]
  constructor
  · rintro rfl; rfl
  · intro h
    exact FieldChart.projective_injective j (Applications.Matroid.KrasnerRecovery.native_injective h)
end PluckerBandFamilies

namespace PluckerBandFamilies
def presentationComparison (G H : GeometryPresentation.{u}) : G.scheme ≅ H.scheme :=
  (ULiftYoneda.fullyFaithful BandSpace.Scheme.{u}).preimageIso
    ((classificationNatIso (GP := G)).symm ≪≫ classificationNatIso (GP := H))
theorem presentationComparison_classify (G H : GeometryPresentation.{u})
    (S : BandSpace.Scheme.{u}) (q : IsomorphismClass S.space.enrichment.sheaf) :
    classificationEquiv (GP := G) S q ≫ (presentationComparison G H).hom =
      classificationEquiv (GP := H) S q := by
  have h := (ULiftYoneda.fullyFaithful BandSpace.Scheme.{u}).map_preimage
    (((classificationNatIso (GP := G)).symm ≪≫ classificationNatIso (GP := H)).hom)
  have he := congrArg (fun f => (f.app (Opposite.op S))
    (ULift.up (classificationEquiv (GP := G) S q))) h
  have hd := congrArg ULift.down he
  change classificationEquiv (GP := G) S q ≫ (presentationComparison G H).hom =
    classificationEquiv (GP := H) S ((classificationEquiv (GP := G) S).symm
      (classificationEquiv (GP := G) S q)) at hd
  simpa only [Equiv.symm_apply_apply] using hd
theorem presentationComparison_hom (G H : GeometryPresentation.{u}) :
    (presentationComparison G H).hom =
      (universalFamily (GP := G)).classifier (GP := H) (S := G.scheme) := by
  have h := presentationComparison_classify G H G.scheme
    (Quotient.mk _ (universalFamily (GP := G)))
  change (universalFamily (GP := G)).classifier (GP := G) ≫ _ = _ at h
  rw [universal_classifier (GP := G), Category.id_comp] at h
  exact h

def presentationComparison_family (G H : GeometryPresentation.{u}) :
    universalFamily (GP := G) ≅
      (universalFamily (GP := H)).pullback
        (BandScalarSheaf.ScalarMap.ofSpaceMap (presentationComparison G H).hom) := by
  rw [presentationComparison_hom]
  exact (universalFamily (GP := G)).universalRecoveryIso (GP := H) (S := G.scheme)

def liftedOriginalComparison : Lifted.geometryScheme.{0} ≅ geometryScheme :=
  presentationComparison liftedPresentation originalPresentation
end PluckerBandFamilies
