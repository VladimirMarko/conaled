import Applications.Geometry.OrderedPluckerGeometry
import Applications.Geometry.PluckerBandGeometry
import Applications.Matroid.OrderedQuadric

/-! # Restriction to increasing pairs identifies the two glued spaces -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory
namespace Applications.Matroid
open Coefficients BandScheme
variable {B C : Type} [CommMonoidWithZero B] [NullRelation B] [Band B]
  [CommMonoidWithZero C] [NullRelation C] [Band C]

namespace PluckerCharts
variable {j k : Coordinate}

def inclusion (j : Coordinate) : affine (Algebra j) ⟶ geometry := geometryChart j

def realize (q : Chart j B) : affine B ⟶ geometry :=
  specMap ((homEquiv j).symm q) ≫ inclusion j

theorem realize_natural (q : Chart j B) (f : Hom B C) :
    specMap f ≫ realize q = realize (q.map f) := by
  unfold realize
  rw [← Category.assoc,← specMap_comp]
  congr 2
  apply (homEquiv j).injective
  rw [homEquiv_natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem realize_universal (j : Coordinate) :
    realize (homEquiv j (Hom.id (Algebra j))) = inclusion j := by
  rw [realize,Equiv.symm_apply_apply,specMap_id]
  exact Category.id_comp _

theorem realize_rechart (q : Chart j B) (h : IsUnit (q.val k)) :
    realize q = realize (q.rechart k h) := by
  let f := (overlapHomEquiv j k).symm (⟨q,h⟩ : OverlapPoint j k B)
  have he : overlapHomEquiv j k f = ⟨q,h⟩ := Equiv.apply_symm_apply _ _
  have key (i l : Coordinate) (g : Hom (OverlapAlgebra i l) B) :
      specMap g ≫ specMap (BandLocalization.unit (Submonoid.powers (coordinate i l))) ≫
        inclusion i = realize (overlapHomEquiv i l g).val := by
    rw [realize,← Category.assoc,← specMap_comp]
    change _ = specMap ((homEquiv i).symm (homEquiv i _)) ≫ _
    rw [Equiv.symm_apply_apply]
    rfl
  have hc : specMap (BandLocalization.unit (Submonoid.powers (coordinate j k))) ≫ inclusion j =
      specMap (transition j k) ≫ specMap (BandLocalization.unit
        (Submonoid.powers (coordinate k j))) ≫ inclusion k := by
    apply BandSpace.toBand.map_injective
    exact (geometryGlueData.toGlueData.glue_condition j k).symm
  have ht := congrArg (fun m => specMap f ≫ m) hc
  rw [key,he,← Category.assoc,← specMap_comp,key,transition_evaluation,he] at ht
  exact ht

end PluckerCharts

namespace PluckerBand
open PluckerCharts (Coordinate)
open PluckerCharts.FieldChart (pair)
variable {j k : Coordinate} {i : Fin 2 → Fin 4}

private theorem increasing (q : Chart i B) : ∃ j, IsUnit (q.val.val (pair j)) := by
  cases subsingleton_or_nontrivial B with
  | inl h =>
    exact ⟨.p12,(Subsingleton.elim (1 : B) (q.val.val (pair .p12))) ▸ isUnit_one⟩
  | inr h =>
    have hp : ∀ a b : Fin 4, a ≠ b → ∃ j, pair j = ![a,b] ∨ pair j = ![b,a] := by decide
    obtain ⟨j,hj⟩ := hp (i 0) (i 1) (q.injective.ne (by decide))
    refine ⟨j,?_⟩
    rcases hj with hj|hj
    · rw [show pair j = i by rw [hj]; ext n; fin_cases n <;> rfl,q.property]
      exact isUnit_one
    rw [show pair j = i ∘ Equiv.swap 0 1 by rw [hj]; ext n; fin_cases n <;> rfl]
    exact q.permute_unit _

theorem quadric_normalize (q : Chart (pair j) B) (h : IsUnit (q.val.val (pair k))) :
    quadricChart k (q.val.normalize (pair k) h) = (quadricChart j q).rechart k h := by
  apply Subtype.ext
  funext l
  exact mul_comm _ _

private def via (q : Chart i B) (h : IsUnit (q.val.val (pair j))) :
    affine B ⟶ PluckerCharts.geometry :=
  PluckerCharts.realize (quadricChart j (q.val.normalize (pair j) h))

private theorem via_eq (q : Chart i B) (h : IsUnit (q.val.val (pair j)))
    (g : IsUnit (q.val.val (pair k))) : via q h = via q g := by
  have hu := q.val.normalize_unit h g
  unfold via
  rw [PluckerCharts.realize_rechart _ (k := k) hu,← quadric_normalize,
    Point.normalize_twice]

private def restrictPair (q : Chart i B) : affine B ⟶ PluckerCharts.geometry :=
  via q (increasing q).choose_spec

private theorem restrictPair_eq (q : Chart i B) (h : IsUnit (q.val.val (pair j))) :
    restrictPair q = via q h := via_eq q _ _

theorem quadric_map (q : Chart (pair j) B) (f : Hom B C) :
    quadricChart j (q.map f) = (quadricChart j q).map f := rfl

/-- Restrict the normalized coordinates to the six increasing pairs.
The target chart may be chosen independently on each source affine. -/
def sixMaps : ChartMaps (Fin 4) 2 PluckerCharts.geometry where
  app := restrictPair
  natural q f := by
    obtain ⟨j,h⟩ := increasing q
    rw [restrictPair_eq q h,restrictPair_eq (j := j) (q.map f) (h.map f.toMonoidWithZeroHom)]
    unfold via
    rw [PluckerCharts.realize_natural,← quadric_map,Point.normalize_map]
    rfl
  normalize q h := by
    obtain ⟨j,g⟩ := increasing q
    rw [restrictPair_eq q g,restrictPair_eq _ (q.val.normalize_unit h g),
      via,via,Point.normalize_twice]

theorem sixMaps_pair (q : Chart (pair j) B) :
    sixMaps.app q = PluckerCharts.realize (quadricChart j q) := by
  have h : IsUnit (q.val.val (pair j)) := q.property.symm ▸ isUnit_one
  change restrictPair q = _
  rw [restrictPair_eq q h,via,Chart.normalize_self]

def fromSixChart (q : PluckerCharts.Chart j B) : affine B ⟶ geometry (Fin 4) 2 :=
  realize ((quadricChart j).symm q)

theorem fromSixChart_natural (q : PluckerCharts.Chart j B) (f : Hom B C) :
    specMap f ≫ fromSixChart q = fromSixChart (q.map f) := by
  rw [fromSixChart,realize_natural,fromSixChart]
  congr 1
  apply (quadricChart j).injective
  rw [quadric_map,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem fromSixChart_rechart (q : PluckerCharts.Chart j B) (h : IsUnit (q.val k)) :
    fromSixChart q = fromSixChart (q.rechart k h) := by
  obtain ⟨p,rfl⟩ := (quadricChart j).surjective q
  rw [fromSixChart,Equiv.symm_apply_apply,fromSixChart,← quadric_normalize (k := k) p h,
    Equiv.symm_apply_apply]
  exact realize_normalize p h

namespace Six
open PluckerCharts (overlapHomEquiv
  geometryGlueData inclusion)

def chart (j : Coordinate) : affine (PluckerCharts.Algebra j) ⟶ geometry (Fin 4) 2 :=
  fromSixChart (PluckerCharts.homEquiv j (Hom.id _))

theorem chart_spec (f : Hom (PluckerCharts.Algebra j) B) :
    specMap f ≫ chart j = fromSixChart (PluckerCharts.homEquiv j f) :=
  fromSixChart_natural (PluckerCharts.homEquiv j (Hom.id _)) f

private theorem rechart (j k : Coordinate) (f : Hom (PluckerCharts.OverlapAlgebra j k) B) :
    fromSixChart (overlapHomEquiv j k f).val =
      fromSixChart (overlapHomEquiv k j (f.comp (PluckerCharts.transition j k))).val := by
  rw [PluckerCharts.transition_evaluation]
  exact fromSixChart_rechart _ (overlapHomEquiv j k f).property

private theorem restrict_chart (j k : Coordinate) (f : Hom (PluckerCharts.OverlapAlgebra j k) B) :
    specMap f ≫ specMap (BandLocalization.unit (Submonoid.powers (PluckerCharts.coordinate j k))) ≫
      chart j = fromSixChart (overlapHomEquiv j k f).val := by
  rw [← Category.assoc,← specMap_comp,chart_spec]
  rfl

theorem agree (j k : Coordinate) :
    specMap (BandLocalization.unit (Submonoid.powers (PluckerCharts.coordinate j k))) ≫ chart j =
      specMap (PluckerCharts.transition j k) ≫
        specMap (BandLocalization.unit (Submonoid.powers (PluckerCharts.coordinate k j))) ≫ chart k := by
  have h := rechart j k (Hom.id _)
  rw [← restrict_chart,← restrict_chart,specMap_id,Category.id_comp] at h
  exact h

def desc : PluckerCharts.geometry ⟶ geometry (Fin 4) 2 :=
  BandSpace.glueDesc geometryGlueData chart
    (fun j k => congrArg (fun f => BandSpace.toBand.map f) (agree j k))

theorem chart_desc (j : Coordinate) : inclusion j ≫ desc = chart j :=
  BandSpace.glueι_desc geometryGlueData chart
    (fun j k => congrArg (fun f => BandSpace.toBand.map f) (agree j k)) j

theorem realize_desc (q : PluckerCharts.Chart j B) :
    PluckerCharts.realize q ≫ desc = fromSixChart q := by
  rw [PluckerCharts.realize,Category.assoc,chart_desc,chart_spec,Equiv.apply_symm_apply]

theorem restrict_extend (q : Chart i B) : sixMaps.app q ≫ desc = realize q := by
  obtain ⟨j,h⟩ := increasing q
  change restrictPair q ≫ desc = _
  rw [restrictPair_eq q h,via,realize_desc,fromSixChart,Equiv.symm_apply_apply]
  exact (realize_normalize q h).symm

theorem extend_restrict (q : PluckerCharts.Chart j B) :
    fromSixChart q ≫ sixMaps.desc = PluckerCharts.realize q := by
  rw [fromSixChart,ChartMaps.realize_desc,sixMaps_pair,Equiv.apply_symm_apply]

end Six

/-- The isomorphism of glued band spaces restricts on each increasing
chart to the coordinate projection, with alternating extension as inverse. -/
def quadricGeometryIso : geometry (Fin 4) 2 ≅ PluckerCharts.geometry where
  hom := sixMaps.desc
  inv := Six.desc
  hom_inv_id := by
    apply BandSpace.glue_hom_ext (atlas (Fin 4) 2).glueData
    change ∀ i : Fin 2 → Fin 4, geometryChart i ≫ _ = geometryChart i ≫ _
    intro i
    rw [← Category.assoc,ChartMaps.chart_desc,ChartMaps.onChart,Six.restrict_extend,
      realize_universal,Category.comp_id]
  inv_hom_id := by
    apply BandSpace.glue_hom_ext PluckerCharts.geometryGlueData
    change ∀ j : Coordinate, PluckerCharts.inclusion j ≫ _ = PluckerCharts.inclusion j ≫ _
    intro j
    rw [← Category.assoc,Six.chart_desc,Six.chart,Six.extend_restrict,
      PluckerCharts.realize_universal,Category.comp_id]

theorem quadricGeometryIso_chart (q : Chart (pair j) B) :
    realize q ≫ quadricGeometryIso.hom = PluckerCharts.realize (quadricChart j q) :=
  (sixMaps.realize_desc q).trans (sixMaps_pair q)

end PluckerBand
end Applications.Matroid
