import Applications.Geometry.OrderedUniversalLine

/-! # Recovering the original generated line from its classifier -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite BandScalarSheaf BandLine
universe u
namespace Applications.Matroid.PluckerBand
variable {E : Type u} {r : ℕ}

namespace Family
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (A : Family E r O)
theorem chartTuple_in_frame (j i : Fin r → E) {V : Opens X} (h : V ≤ A.chartOpen j)
    (e : Frame A.line.action V)
    (he : e.equiv V le_rfl 1 = A.line.action.restrict (show V ≤ ⊤ from le_top) (A.sections j)) :
    O.1.map (homOfLE h).op (A.chartTuple j i) =
      (e.equiv V le_rfl).symm (A.line.action.restrict le_top (A.sections i)) :=
  Line.pivotCoefficient_in_frame A.sections j i h e he
end Family

variable [Finite E]
theorem universalProjection_chart (j : Fin r → E) :
    universalProjection j (le_refl (universalOpen j)) = (BandSpace.openImageIso (geometryChart j)).inv := by
  apply (cancel_mono (geometryChart j)).mp
  rw [universalProjection_fac, BandSpace.openImageIso_inv_map]
  rfl

section
variable {X : BandSpace.Space.{u}} (g : X ⟶ geometry E r) (j i : Fin r → E)
    {V : Opens X.toMonoid} (h : V ≤ (ScalarMap.ofSpaceMap g).pre (universalOpen j))
    (k : BandSpace.openRestrict X V ⟶ BandSpace.openRestrict (geometry E r) (universalOpen j))
    (hk : BandSpace.openInclusion X V ≫ g = k ≫ BandSpace.openInclusion (geometry E r) (universalOpen j))
include hk in
theorem universal_pull_coordinate :
    (BandSpace.openSectionsIso X V).hom
      ((ScalarMap.ofSpaceMap g).app h ((universalChart j (universalOpen j) le_rfl).val.val i)) =
      BandAffineMaps.bandGlobalPull (k ≫ universalProjection j le_rfl) (chartCoordinate j i) := by
  rw [BandSpace.openSections_map_square g h k hk, BandAffineMaps.bandGlobalPull_comp]
  apply congrArg (k.toMap.app ⊤)
  exact congrArg (fun f : (BandSpace.openRestrict (geometry E r) (universalOpen j)).enrichment.obj ⊤ ⟶
    (BandSpace.openRestrict (geometry E r) (universalOpen j)).enrichment.obj ⊤ =>
      f (BandAffineMaps.bandGlobalPull (universalProjection j le_rfl) (chartCoordinate j i)))
    (BandSpace.openSectionsIso (geometry E r) (universalOpen j)).inv_hom_id

include hk in
theorem universal_pull_section_coordinate :
    (BandSpace.openSectionsIso X V).hom
      ((((universalCocycle E r).pullbackFrame (ScalarMap.ofSpaceMap g) universalOpen_cover j).equiv V h).symm
        (((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).line.action.restrict le_top
          (((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).sections i))) =
      BandAffineMaps.bandGlobalPull (k ≫ universalProjection j le_rfl) (chartCoordinate j i) := by
  have he := (universalCocycle E r).pullbackFrame_global_section (ScalarMap.ofSpaceMap g)
    universalOpen_cover j (universalSection i) V h
  change (((universalCocycle E r).pullbackFrame (ScalarMap.ofSpaceMap g) universalOpen_cover j).equiv V h).symm
    (((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).line.action.restrict le_top
      (((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).sections i)) = _ at he
  rw [he]
  change (BandSpace.openSectionsIso X V).hom
    ((ScalarMap.ofSpaceMap g).app h
      ((((universalCocycle E r).frame j).equiv (universalOpen j) le_rfl).symm
        ((universalLine E r).action.restrict le_top (universalSection i)))) = _
  rw [universalSection_coefficient]
  exact universal_pull_coordinate g j i h k hk
end

namespace Family
variable {S : BandSpace.Scheme.{u}} (A : Family E r S.space.enrichment.sheaf)
theorem chartOpen_le_classifier_pre (j : Fin r → E) :
    A.chartOpen j ≤ (ScalarMap.ofSpaceMap A.classifier).pre (universalOpen j) := by
  intro x hx
  have he := congrArg (fun f : BandSpace.openRestrict S.space (A.chartOpen j) ⟶ (geometry E r) =>
    f.hom.hom.base ⟨x, hx⟩) (A.classifier_chart j)
  exact ⟨(A.classifierChart j).hom.hom.base ⟨x, hx⟩, he.symm⟩
def classifierChartImage (j : Fin r → E) :
    BandSpace.openRestrict S.space (A.chartOpen j) ⟶ BandSpace.openRestrict (geometry E r) (universalOpen j) :=
  A.classifierChart j ≫ (BandSpace.openImageIso (geometryChart j)).hom
theorem classifierChartImage_fac (j : Fin r → E) :
    BandSpace.openInclusion S.space (A.chartOpen j) ≫ A.classifier =
      A.classifierChartImage j ≫ BandSpace.openInclusion (geometry E r) (universalOpen j) := by
  exact (A.classifier_chart j).trans ((congrArg (fun m => A.classifierChart j ≫ m)
    (BandSpace.openImageIso_hom_inclusion (geometryChart j))).symm.trans
      (Category.assoc _ _ _).symm)

def universalPullFrame (j : Fin r → E) :
    Frame ((universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier)).line.action (A.chartOpen j) :=
  ((universalCocycle E r).pullbackFrame (ScalarMap.ofSpaceMap A.classifier) universalOpen_cover j).restrict
    (A.chartOpen_le_classifier_pre j)

theorem universalPullFrame_coordinate (j i : Fin r → E) :
    ((A.universalPullFrame j).equiv (A.chartOpen j) le_rfl).symm
      (((universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier)).line.action.restrict le_top
        (((universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier)).sections i)) = A.chartTuple j i := by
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

def universalLocalMap (j : Fin r → E) :
    LocalHom A.line.action ((universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier)).line.action (A.chartOpen j) :=
  (A.chartFrame j).localMap (A.universalPullFrame j)
theorem universalLocalMap_section (j i : Fin r → E) {V : Opens S.space.toMonoid} (h : V ≤ A.chartOpen j) :
    (A.universalLocalMap j).app V h (A.line.action.restrict le_top (A.sections i)) =
      ((universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier)).line.action.restrict le_top
        (((universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier)).sections i) := by
  apply ((A.universalPullFrame j).equiv V h).symm.injective
  change ((A.universalPullFrame j).equiv V h).symm
    ((A.universalPullFrame j).equiv V h (((A.chartFrame j).equiv V h).symm _)) = _
  rw [Equiv.symm_apply_apply, ← A.chartTuple_restrict]
  have he := (A.universalPullFrame j).symm_naturality h le_rfl
    (((universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier)).line.action.restrict le_top
      (((universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier)).sections i))
  rw [Action.restrict_restrict, A.universalPullFrame_coordinate] at he
  exact he.symm

theorem universalLocalMap_compatible : LocalHom.Compatible (A.universalLocalMap) := by
  intro j k V hj hk x
  let e := A.chartFrame j
  have hx : x = A.line.action.smul V ((e.equiv V hj).symm x)
      (A.line.action.restrict le_top (A.sections j)) := by
    rw [← A.chartFrame_one_restrict j hj]
    exact ((e.equiv V hj).apply_symm_apply x).symm.trans
      (by rw [← e.map_smul, mul_one])
  rw [hx, (A.universalLocalMap j).map_smul, (A.universalLocalMap k).map_smul,
    A.universalLocalMap_section, A.universalLocalMap_section]

def universalRecoveryHom : A ⟶ (universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier) where
  linear := LocalHom.glue (A.universalLocalMap) A.universalLocalMap_compatible
    A.chartOpen_cover
  section_eq i := by
    let B := (universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier)
    apply B.line.action.sheaf.eq_of_locally_eq' A.chartOpen ⊤
      (fun _ => homOfLE le_top) (by intro x _; exact Opens.mem_iSup.mpr (A.chartOpen_cover x))
    intro j
    change B.line.action.restrict le_top
      ((LocalHom.glue (A.universalLocalMap) A.universalLocalMap_compatible _).hom.app (op ⊤) (A.sections i)) = _
    rw [← Action.Hom.naturality, LocalHom.glue_local _ _ _ j _ le_rfl]
    exact A.universalLocalMap_section j i le_rfl

def universalRecoveryIso : A ≅ (universalFamily E r).pullback (ScalarMap.ofSpaceMap A.classifier) :=
  asIso A.universalRecoveryHom
end Family

end Applications.Matroid.PluckerBand
