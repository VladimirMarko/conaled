import Applications.Geometry.OrderedLineFamily
import Applications.Geometry.OrderedPluckerGeometry
import Applications.Geometry.BandAffineMaps

/-! # Classification by gluing the normalized tuples -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite BandScalarSheaf BandLine
universe u
namespace Applications.Matroid.PluckerBand
variable {E : Type u} {r : ℕ}
variable {X : BandSpace.Space.{u}} (hX : BandSpace.LocallyAffine X)
def affineTargetChartEquiv (j : Fin r → E) :
    (X ⟶ chartSpace j) ≃ Chart j (X.enrichment.obj ⊤) :=
  (BandAffineMaps.affineTargetEquiv hX).trans (chartHomEquiv j)
def affineTargetOverlapEquiv (j k : Fin r → E) :
    (X ⟶ patchSpace j {j,k}) ≃ Patch j {j,k} (X.enrichment.obj ⊤) :=
  (BandAffineMaps.affineTargetEquiv hX).trans (patchHomEquiv j {j,k})

def pairSwap (j k : Fin r → E) : patchSpace j {j,k} ⟶ patchSpace k {k,j} :=
  patchMap j (by simp) (by grind)

theorem affineTargetOverlap_chart (j k : Fin r → E) (F : X ⟶ patchSpace j {j,k}) :
    affineTargetChartEquiv hX j (F ≫ patchι j {j,k}) =
      (affineTargetOverlapEquiv hX j k F).val := by
  change chartHomEquiv j (BandAffineMaps.bandGlobalPull (F ≫ BandScheme.specMap _)) = _
  rw [BandAffineMaps.bandGlobalPull_target]
  rfl

theorem affineTargetOverlap_transition (j k : Fin r → E) (F : X ⟶ patchSpace j {j,k}) :
    affineTargetOverlapEquiv hX k j (F ≫ pairSwap j k) =
      ((affineTargetOverlapEquiv hX j k F).change (by simp)).forget (by grind) := by
  unfold pairSwap patchMap
  rw [← Category.assoc]
  change patchHomEquiv k {k,j} (BandAffineMaps.bandGlobalPull
    ((F ≫ BandScheme.specMap _) ≫ BandScheme.specMap _)) = _
  rw [BandAffineMaps.bandGlobalPull_target,BandAffineMaps.bandGlobalPull_target,
    restrictPatch_evaluation,transition_evaluation]
  rfl

variable [Finite E]
theorem maps_agree_after_rechart (j k : Fin r → E) (F : X ⟶ chartSpace j) (G : X ⟶ chartSpace k)
    (hu : IsUnit ((affineTargetChartEquiv hX j F).val.val k))
    (he : (affineTargetChartEquiv hX j F).val.normalize k hu = affineTargetChartEquiv hX k G) :
    F ≫ geometryChart j = G ≫ geometryChart k := by
  let P : Patch j {j,k} (X.enrichment.obj ⊤) := ⟨affineTargetChartEquiv hX j F,by
    rintro i (rfl|hi)
    · rw [(affineTargetChartEquiv hX _ F).property]; exact isUnit_one
    rwa [Set.mem_singleton_iff.mp hi]⟩
  let H := (affineTargetOverlapEquiv hX j k).symm P
  have hH : affineTargetOverlapEquiv hX j k H = P :=
    (affineTargetOverlapEquiv hX j k).apply_symm_apply P
  have hF : H ≫ patchι j {j,k} = F := by
    apply (affineTargetChartEquiv hX j).injective
    rw [affineTargetOverlap_chart, hH]
  have hG : (H ≫ pairSwap j k) ≫ patchι k {k,j} = G := by
    apply (affineTargetChartEquiv hX k).injective
    rw [affineTargetOverlap_chart, affineTargetOverlap_transition, hH]
    exact he
  rw [← hF, ← hG]
  simp only [Category.assoc]
  congr 1
  exact compatible j k

theorem rechart_of_maps_agree (j k : Fin r → E) (F : X ⟶ chartSpace j) (G : X ⟶ chartSpace k)
    (he : F ≫ geometryChart j = G ≫ geometryChart k) :
    ∃ hu : IsUnit ((affineTargetChartEquiv hX j F).val.val k),
      (affineTargetChartEquiv hX j F).val.normalize k hu = affineTargetChartEquiv hX k G := by
  let s := PullbackCone.mk F G he
  let H : X ⟶ patchSpace j {j,k} := (overlapIsLimit j k).lift s
  have hF : H ≫ patchι j {j,k} = F := (overlapIsLimit j k).fac s WalkingCospan.left
  have hG : (H ≫ pairSwap j k) ≫ patchι k {k,j} = G :=
    (overlapIsLimit j k).fac s WalkingCospan.right
  let P := affineTargetOverlapEquiv hX j k H
  have hf : affineTargetChartEquiv hX j F = P.val := by
    rw [← hF, affineTargetOverlap_chart]
  have hg : affineTargetChartEquiv hX k G =
      P.val.val.normalize k (P.property k (by simp)) := by
    rw [← hG, affineTargetOverlap_chart, affineTargetOverlap_transition]
    rfl
  have hu : IsUnit ((affineTargetChartEquiv hX j F).val.val k) := by
    rw [hf]; exact P.property k (by simp)
  refine ⟨hu, ?_⟩
  simp only [hf, hg]

namespace Family
variable {S : BandSpace.Scheme.{u}} (A : Family E r S.space.enrichment.sheaf)
def chartScalars (j : Fin r → E) : Applications.Matroid.Coefficients.Hom (S.space.enrichment.obj (A.chartOpen j))
    ((BandSpace.openRestrict S.space (A.chartOpen j)).enrichment.obj ⊤) :=
  S.space.enrichment.presheaf.map (homOfLE (show
    (A.chartOpen j).isOpenEmbedding.functor.obj ⊤ ≤ A.chartOpen j from by
      rintro _ ⟨x, _, rfl⟩
      exact x.property)).op

def classifierChart (j : Fin r → E) :
    BandSpace.openRestrict S.space (A.chartOpen j) ⟶ chartSpace j :=
  BandAffineMaps.ofGlobal (BandSpace.LocallyAffine.of_openImmersion
    (BandSpace.openInclusion S.space (A.chartOpen j)) S.locallyAffine)
      ((chartHomEquiv j).symm ((A.normalizedChart j).map (A.chartScalars j)))

omit [Finite E] in
theorem classifierChart_coordinate (j i : Fin r → E) :
    BandAffineMaps.bandGlobalPull (A.classifierChart j) (chartCoordinate j i) =
      A.chartScalars j (A.chartTuple j i) := by
  rw [classifierChart, BandAffineMaps.ofGlobal_globalPull, chartHomEquiv_symm_coordinate]
  rfl

omit [Finite E] in
theorem classifierChart_restrict_coordinate (j i : Fin r → E) {V : Opens S.space.toMonoid}
    (h : V ≤ A.chartOpen j) :
    BandAffineMaps.bandGlobalPull (BandSpace.openRestrictionMap S.space h ≫ A.classifierChart j)
      (chartCoordinate j i) = S.space.enrichment.presheaf.map
        (homOfLE (show V.isOpenEmbedding.functor.obj ⊤ ≤ A.chartOpen j from by
          rintro _ ⟨x, _, rfl⟩; exact h x.property)).op (A.chartTuple j i) := by
  rw [BandAffineMaps.bandGlobalPull_comp]
  change (BandSpace.openRestrictionMap S.space h).toMap.app ⊤
    (BandAffineMaps.bandGlobalPull (A.classifierChart j) (chartCoordinate j i)) = _
  rw [A.classifierChart_coordinate, BandSpace.openRestrictionMap_app_top]
  change (S.space.enrichment.presheaf.map _ ≫ S.space.enrichment.presheaf.map _) (A.chartTuple j i) = _
  rw [← S.space.enrichment.presheaf.map_comp]
  rfl

omit [Finite E] in
theorem classifierChart_restrict (j : Fin r → E) {V : Opens S.space.toMonoid}
    (h : V ≤ A.chartOpen j) :
    affineTargetChartEquiv (BandSpace.LocallyAffine.of_openImmersion
      (BandSpace.openInclusion S.space V) S.locallyAffine) j
      (BandSpace.openRestrictionMap S.space h ≫ A.classifierChart j) =
        (A.normalizedChart j).map (S.space.enrichment.presheaf.map
          (homOfLE (show V.isOpenEmbedding.functor.obj ⊤ ≤ A.chartOpen j from by
            rintro _ ⟨x, _, rfl⟩; exact h x.property)).op) := by
  apply Subtype.ext
  apply Point.ext
  intro i
  exact A.classifierChart_restrict_coordinate j i h

theorem classifierChart_compatible (j k : Fin r → E) :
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
  have hu : IsUnit ((affineTargetChartEquiv hP j F).val.val k) := by
    rw [hF]
    exact A.chartTuple_overlap_unit j k hj hk
  have he : (affineTargetChartEquiv hP j F).val.normalize k hu = affineTargetChartEquiv hP k G := by
    simp only [hF, hG]
    exact A.normalizedChart_rechart j k hj hk
  exact (Category.assoc _ _ _).symm.trans
    ((maps_agree_after_rechart hP j k F G hu he).trans (Category.assoc _ _ _))

omit [Finite E] in
theorem chartIndexSup : iSup A.chartOpen = ⊤ :=
  (A.line.generates_iff_frameLocus_cover A.sections).mp A.generates

def classifier : S.space ⟶ geometry E r :=
  BandSpace.glueOpenCover A.chartOpen A.chartIndexSup
    (fun j => A.classifierChart j ≫ geometryChart j)
    (fun j k => A.classifierChart_compatible j k)

theorem classifier_chart (j : Fin r → E) :
    BandSpace.openInclusion S.space (A.chartOpen j) ≫ A.classifier (S := S) =
      A.classifierChart j ≫ geometryChart j := by
  exact BandSpace.glueOpenCover_fac A.chartOpen A.chartIndexSup
    (fun j => A.classifierChart j ≫ geometryChart j)
    (fun j k => A.classifierChart_compatible j k) j

variable {S : BandSpace.Scheme.{u}} {A B : Family E r S.space.enrichment.sheaf}
theorem Hom.classifier_eq (f : A ⟶ B) : A.classifier = B.classifier := by
  apply BandSpace.openCover_hom_ext A.chartOpen A.chartIndexSup
  intro j
  have hAB : A.chartOpen j ≤ B.chartOpen j := le_of_eq (f.chartOpen_eq j)
  have hc : A.classifierChart j = BandSpace.openRestrictionMap S.space hAB ≫ B.classifierChart j := by
    apply BandAffineMaps.band_hom_ext
    apply (chartHomEquiv j).injective
    apply Subtype.ext
    apply Point.ext
    intro i
    change BandAffineMaps.bandGlobalPull (A.classifierChart j) (chartCoordinate j i) =
      BandAffineMaps.bandGlobalPull (BandSpace.openRestrictionMap S.space hAB ≫ B.classifierChart j) (chartCoordinate j i)
    rw [A.classifierChart_coordinate, B.classifierChart_restrict_coordinate]
    exact f.chartTuple_eq j i (by rintro _ ⟨x, _, rfl⟩; exact x.property)
      (by rintro _ ⟨x, _, rfl⟩; exact hAB x.property)
  change BandSpace.openInclusion S.space (A.chartOpen j) ≫ A.classifier =
    BandSpace.openInclusion S.space (A.chartOpen j) ≫ B.classifier
  rw [A.classifier_chart, hc, Category.assoc]
  rw [← BandSpace.openRestrictionMap_fac S.space hAB, Category.assoc, B.classifier_chart]
end Family

def classifyingMap (E : Type u) [Finite E] (r : ℕ) (S : BandSpace.Scheme.{u}) :
    IsomorphismClass E r S.space.enrichment.sheaf → (S.space ⟶ geometry E r) :=
  Quotient.lift (fun A => A.classifier) (by
    intro A B h
    obtain ⟨e⟩ := h
    exact e.hom.classifier_eq)

end Applications.Matroid.PluckerBand
