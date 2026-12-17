import Applications.Geometry.OrderedAffineFamilies

/-! # The affine functor of points of the ordered Plücker scheme -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite BandScalarSheaf BandLine
universe u
namespace Applications.Matroid.PluckerBand
open Coefficients
variable {E B C : Type u} {r : ℕ} [CommMonoidWithZero B] [NullRelation B] [Band B]
  [CommMonoidWithZero C] [NullRelation C] [Band C] [Finite E]

abbrev affineBase (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] :
    BandSpace.Scheme.{u} :=
  ⟨BandScheme.affine B,BandSpace.locallyAffine_affine (BandCat.of B)⟩

def affinePointEquiv (B E : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B]
    [Finite E] (r : ℕ) : PrimitiveClass B E r ≃ (BandScheme.affine B ⟶ geometry E r) :=
  (affineFamilyEquiv B E r).trans (classificationEquiv E r (affineBase B))

theorem affinePointEquiv_naturality (f : Hom B C) (p : PrimitiveClass B E r) :
    affinePointEquiv C E r (p.map f) = BandScheme.specMap f ≫ affinePointEquiv B E r p := by
  unfold affinePointEquiv
  rw [Equiv.trans_apply,Equiv.trans_apply,affineFamilyEquiv_naturality]
  exact classificationEquiv_naturality (S := affineBase C) (T := affineBase B) _ _

variable {j : Fin r → E} (q : Chart j B)

omit [Finite E] in
private theorem chart_global_frame :
    (regularFrame (affineSheaf B) ⊤).equiv ⊤ le_rfl 1 =
      q.primitive.family.line.action.restrict (show ⊤ ≤ ⊤ from le_rfl)
        (q.primitive.family.sections j) := by
  rw [Action.restrict_refl]
  change 1 = BandSheaf.constant ⊤ (q.val.val j)
  rw [q.property,map_one]

omit [Finite E] in
theorem Chart.global_pivot : ⊤ ≤ q.primitive.family.chartOpen j :=
  q.primitive.family.line.le_frameLocus _ ⟨regularFrame _ ⊤,chart_global_frame q⟩

omit [Finite E] in
theorem Chart.constant_coordinate (i : Fin r → E) :
    (affineSheaf B).1.map (homOfLE q.global_pivot).op (q.primitive.family.chartTuple j i) =
      BandSheaf.constant ⊤ (q.val.val i) := by
  rw [Family.chartTuple_in_frame _ j i q.global_pivot (regularFrame _ ⊤) (chart_global_frame q),
    Action.restrict_refl]
  rfl

omit [Finite E] in
theorem Chart.constant_chart_map :
    BandSpace.openRestrictionMap (BandScheme.affine B) q.global_pivot ≫
      q.primitive.family.classifierChart (S := affineBase B) j =
    BandSpace.openInclusion (BandScheme.affine B) ⊤ ≫
      BandScheme.specMap ((chartHomEquiv j).symm q) := by
  apply BandAffineMaps.band_hom_ext
  apply (chartHomEquiv j).injective
  apply Subtype.ext
  apply Point.ext
  intro i
  rw [chartHomEquiv_apply,chartHomEquiv_apply,q.primitive.family.classifierChart_restrict_coordinate (S := affineBase B) j i q.global_pivot,
    BandAffineMaps.bandGlobalPull_comp,BandAffineMaps.bandGlobalPull_specMap,
    Hom.comp_apply,Hom.comp_apply,chartHomEquiv_symm_coordinate]
  let X := BandScheme.affine B
  refine Eq.trans ?_ (congrArg (BandSpace.openSectionsIso X ⊤).hom (q.constant_coordinate i))
  change _ = (X.enrichment.presheaf.map (homOfLE q.global_pivot).op ≫
    (BandSpace.openSectionsIso X ⊤).hom) (q.primitive.family.chartTuple j i)
  change _ = (X.enrichment.presheaf.map _ ≫ X.enrichment.presheaf.map _)
    (q.primitive.family.chartTuple j i)
  rw [← X.enrichment.presheaf.map_comp]
  rfl

/-- The abstract classifier agrees with the given normalized chart map. -/
theorem affinePointEquiv_chart :
    affinePointEquiv B E r q.primitive.toClass = realize q := by
  change q.primitive.family.classifier (S := affineBase B) = _
  apply BandSpace.openCover_hom_ext (fun _ : PUnit.{u+1} => ⊤) (by simp)
  intro _
  rw [← BandSpace.openRestrictionMap_fac (BandScheme.affine B) q.global_pivot,
    Category.assoc,q.primitive.family.classifier_chart (S := affineBase B) j,← Category.assoc,Chart.constant_chart_map]
  rw [BandSpace.openRestrictionMap_fac, Category.assoc,realize]

theorem affinePointEquiv_normalize (p : Primitive B E r) (h : IsUnit (p.val.val j)) :
    affinePointEquiv B E r p.toClass = realize (p.val.normalize j h) := by
  rw [← affinePointEquiv_chart,p.normalize_class]

/-- Factoring through the specified chart requires a unit at its pivot. -/
theorem affinePointEquiv_in_chart (p : Primitive B E r) (i : Fin r → E) :
    (∃ g : BandScheme.affine B ⟶ chartSpace i,
      g ≫ geometryChart i = affinePointEquiv B E r p.toClass) ↔ IsUnit (p.val.val i) := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨f,rfl⟩ := BandScheme.affineHomEquiv.surjective g
    let q := chartHomEquiv i f
    have he : realize q = affinePointEquiv B E r p.toClass := by
      rw [realize,show q = chartHomEquiv i f from rfl,Equiv.symm_apply_apply]
      exact hg
    rw [← affinePointEquiv_chart] at he
    have hc := (Primitive.toClass_eq p q.primitive).mp ((affinePointEquiv B E r).injective he.symm)
    obtain ⟨u,hu⟩ := (Primitive.commonUnit_iff _ _).mp hc
    rw [hu]
    exact u.isUnit.mul (show IsUnit (q.val.val i) by rw [q.property]; exact isUnit_one)
  intro h
  exact ⟨_,(affinePointEquiv_normalize p h).symm⟩

section Idyll
variable {F G : Type u} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]

def idyllPointEquiv : (BandScheme.affine F ⟶ geometry E r) ≃ StrongCoefficientMatroid F E r :=
  (affinePointEquiv F E r).symm.trans primitiveProjectiveEquiv

theorem idyllPointEquiv_naturality (f : Hom F G) (g : BandScheme.affine F ⟶ geometry E r) :
    idyllPointEquiv (BandScheme.specMap f ≫ g) = StrongCoefficientMatroid.map f (idyllPointEquiv g) := by
  obtain ⟨p,rfl⟩ := (affinePointEquiv F E r).surjective g
  rw [← affinePointEquiv_naturality]
  simp only [idyllPointEquiv,Equiv.trans_apply,Equiv.symm_apply_apply,primitiveProjectiveEquiv_map]

theorem idyllPointEquiv_chart (p : Chart j F) : idyllPointEquiv (realize p) = p.project := by
  rw [← affinePointEquiv_chart,idyllPointEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem idyllPointEquiv_bases (p : Primitive F E r) (I : Set E) :
    (idyllPointEquiv (affinePointEquiv F E r p.toClass)).native.IsBase I ↔
      ∃ i, Set.range i = I ∧ p.val.val i ≠ 0 := by
  rw [idyllPointEquiv,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem factors_chart_iff (g : BandScheme.affine F ⟶ geometry E r) (i : Fin r → E) :
    (∃ p : Chart i F, realize p = g) ↔ (idyllPointEquiv g).native.IsBase (Set.range i) := by
  rw [← Chart.covers]
  exact exists_congr fun p => by rw [← idyllPointEquiv_chart,idyllPointEquiv.injective.eq_iff]

end Idyll

end Applications.Matroid.PluckerBand
