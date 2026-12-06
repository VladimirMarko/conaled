import Applications.Geometry.BandGluing
import Applications.Geometry.BandUniverse
import Applications.Matroid.PluckerChartOverlap
import Applications.Matroid.PluckerLocalization
import Applications.Matroid.PositiveBlueprintLocalization

/-! # Geometry of the six Plücker charts

The affine spaces and their overlap maps retain the existing chart bands and
localized coordinate ratios.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open PointedMonoidAlgebra PointedMonoidSpectrum PointedMonoidSheaf
open Applications.Matroid.Coefficients
universe u v
namespace Applications.Matroid.PluckerCharts

/-- The actual affine band space of a normalized chart. -/
def chartSpace (j : Coordinate) := BandScheme.affine (Algebra j)

/-- The principal overlap in the first chart. -/
def overlapSpace (j k : Coordinate) := BandScheme.affine (OverlapAlgebra j k)

/-- Restriction to a coordinate-unit open. -/
def overlapι (j k : Coordinate) : overlapSpace j k ⟶ chartSpace j :=
  BandScheme.specMap (BandLocalization.unit _)

instance overlapι_open (j k : Coordinate) : BandSpace.IsOpenImmersion (overlapι j k) :=
  BandScheme.principal_isOpenImmersion _ _

/-- Ratio changes are intrinsic geometric maps. -/
def transitionMap (j k : Coordinate) : overlapSpace j k ⟶ overlapSpace k j :=
  BandScheme.specMap (transition j k)

/-- The algebraic inverse is also an inverse on spaces and sheaves. -/
def transitionIso (j k : Coordinate) : overlapSpace j k ≅ overlapSpace k j where
  hom := transitionMap j k
  inv := transitionMap k j
  hom_inv_id := by
    change BandScheme.specMap _ ≫ BandScheme.specMap _ = _
    rw [← BandScheme.specMap_comp, transition_inverse, BandScheme.specMap_id]
    rfl
  inv_hom_id := by
    change BandScheme.specMap _ ≫ BandScheme.specMap _ = _
    rw [← BandScheme.specMap_comp, transition_inverse, BandScheme.specMap_id]
    rfl

/-- The doubly localized space of a triple overlap. -/
def tripleSpace (j k l : Coordinate) := BandScheme.affine (TripleAlgebra j k l)

def tripleLeft (j k l : Coordinate) : tripleSpace j k l ⟶ overlapSpace j k :=
  BandScheme.specMap (pairToTriple j k l)

def tripleRight (j k l : Coordinate) : tripleSpace j k l ⟶ overlapSpace j l :=
  BandScheme.specMap (otherPairToTriple j k l)

instance tripleLeft_open (j k l : Coordinate) : BandSpace.IsOpenImmersion (tripleLeft j k l) :=
  BandScheme.principal_isOpenImmersion _ _

/-- Rotating a triple overlap is induced by the existing localized ratio map. -/
def tripleTransitionMap (j k l : Coordinate) : tripleSpace j k l ⟶ tripleSpace k l j :=
  BandScheme.specMap (tripleTransition j k l)

theorem geometric_transition_restriction (j k l : Coordinate) :
    tripleTransitionMap j k l ≫ tripleRight k l j = tripleLeft j k l ≫ transitionMap j k := by
  change BandScheme.specMap _ ≫ BandScheme.specMap _ = BandScheme.specMap _ ≫ BandScheme.specMap _
  rw [← BandScheme.specMap_comp, ← BandScheme.specMap_comp, transition_restriction]

theorem geometric_triple_cocycle (j k l : Coordinate) :
    tripleTransitionMap j k l ≫ tripleTransitionMap k l j ≫ tripleTransitionMap l j k = 𝟙 _ := by
  change BandScheme.specMap _ ≫ BandScheme.specMap _ ≫ BandScheme.specMap _ = _
  rw [← BandScheme.specMap_comp, ← BandScheme.specMap_comp,
    ← Hom.comp_assoc, tripleTransition_cocycle, BandScheme.specMap_id]
  rfl

theorem triple_square (j k l : Coordinate) :
    tripleLeft j k l ≫ overlapι j k = tripleRight j k l ≫ overlapι j l := by
  change BandScheme.specMap _ ≫ BandScheme.specMap _ = BandScheme.specMap _ ≫ BandScheme.specMap _
  rw [← BandScheme.specMap_comp, ← BandScheme.specMap_comp]
  congr 1
  apply (homEquiv j).injective
  apply Subtype.ext
  funext i
  exact (otherPairToTriple_coordinate j k l i).symm

/-- Triple localization is the inverse image of the second coordinate-unit open. -/
theorem triple_range (j k l : Coordinate) :
    Set.range (tripleLeft j k l).hom.hom.base =
      (overlapι j k).hom.hom.base ⁻¹' Set.range (overlapι j l).hom.hom.base := by
  change Set.range (affineMap (PointedMonoidLocalization.of _)).hom.base =
    (affineMap (PointedMonoidLocalization.of _)).hom.base ⁻¹'
      Set.range (affineMap (PointedMonoidLocalization.of _)).hom.base
  rw [PointedMonoidScheme.principal_range, PointedMonoidScheme.principal_range]
  rfl

/-- The specified doubly localized band is the geometric intersection of
principal overlaps, for arbitrary intrinsic test spaces. -/
def triplePullbackIsLimit (j k l : Coordinate) :
    IsLimit (PullbackCone.mk (tripleLeft j k l) (tripleRight j k l) (triple_square j k l)) :=
  BandSpace.openPullbackIsLimit _ _ _ _ (triple_square j k l) (triple_range j k l)

/-- The equivalent native band-sheaf chart. -/
def nativeChart (j : Coordinate) := BandSpace.toBand.obj (chartSpace j)
def nativeOverlap (j k : Coordinate) := BandSpace.toBand.obj (overlapSpace j k)
def nativeι (j k : Coordinate) : nativeOverlap j k ⟶ nativeChart j :=
  BandSpace.toBand.map (overlapι j k)

instance nativeι_open (j k : Coordinate) : SheafedSpace.IsOpenImmersion (nativeι j k) :=
  overlapι_open j k

/-- Triple localization also represents the pullback in native band sheaves. -/
def nativeTripleIsLimit (j k l : Coordinate) :
    IsLimit (PullbackCone.mk (BandSpace.toBand.map (tripleLeft j k l))
      (BandSpace.toBand.map (tripleRight j k l))
      (congrArg (fun f => BandSpace.toBand.map f) (triple_square j k l))) := by
  letI : SheafedSpace.IsOpenImmersion (tripleLeft j k l).toMap.toBand := tripleLeft_open j k l
  letI : SheafedSpace.IsOpenImmersion (overlapι j l).toMap.toBand := overlapι_open j l
  exact BandSpace.nativeOpenPullbackIsLimit _ _ _ _
    (congrArg (fun f => BandSpace.toBand.map f) (triple_square j k l)) (triple_range j k l)

/-- Comparison with the canonical native pullback used by gluing. -/
def nativeTripleIso (j k l : Coordinate) :
    BandSpace.toBand.obj (tripleSpace j k l) ≅ pullback (nativeι j k) (nativeι j l) :=
  (nativeTripleIsLimit j k l).conePointUniqueUpToIso (pullback.isLimit _ _)

@[reassoc (attr := simp)] theorem nativeTripleIso_fst (j k l : Coordinate) :
    (nativeTripleIso j k l).hom ≫ pullback.fst _ _ = BandSpace.toBand.map (tripleLeft j k l) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left

@[reassoc (attr := simp)] theorem nativeTripleIso_snd (j k l : Coordinate) :
    (nativeTripleIso j k l).hom ≫ pullback.snd _ _ = BandSpace.toBand.map (tripleRight j k l) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right

/-- Rotation transported to the canonical pullbacks; it is still the checked
localized ratio map between the specified triple bands. -/
def nativeRotation (j k l : Coordinate) :
    pullback (nativeι j k) (nativeι j l) ⟶ pullback (nativeι k l) (nativeι k j) :=
  (nativeTripleIso j k l).inv ≫ BandSpace.toBand.map (tripleTransitionMap j k l) ≫
    (nativeTripleIso k l j).hom

theorem nativeRotation_fac (j k l : Coordinate) :
    nativeRotation j k l ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ BandSpace.toBand.map (transitionMap j k) := by
  apply (cancel_epi (nativeTripleIso j k l).hom).mp
  simp only [nativeRotation, Iso.hom_inv_id_assoc, Category.assoc, nativeTripleIso_snd,
    nativeTripleIso_fst_assoc]
  exact congrArg (fun f => BandSpace.toBand.map f) (geometric_transition_restriction j k l)

theorem nativeRotation_cocycle (j k l : Coordinate) :
    nativeRotation j k l ≫ nativeRotation k l j ≫ nativeRotation l j k = 𝟙 _ := by
  apply (cancel_epi (nativeTripleIso j k l).hom).mp
  simp only [nativeRotation, Iso.hom_inv_id_assoc, Category.assoc, Category.comp_id]
  have h := congrArg (fun f => BandSpace.toBand.map f) (geometric_triple_cocycle j k l)
  change BandSpace.toBand.map (tripleTransitionMap j k l) ≫
    BandSpace.toBand.map (tripleTransitionMap k l j) ≫
    BandSpace.toBand.map (tripleTransitionMap l j k) = 𝟙 _ at h
  rw [← Category.assoc, ← Category.assoc, Category.assoc _
    (BandSpace.toBand.map (tripleTransitionMap k l j)), h, Category.id_comp]

theorem transition_self (j : Coordinate) : transition j j = Hom.id _ := by
  apply (overlapHomEquiv j j).injective
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change transition j j (overlapCoordinate j j i) = overlapCoordinate j j i
  rw [transition_coordinate]
  have hu : (overlapHomEquiv j j (Hom.id _)).property.unit = 1 := by
    apply Units.ext
    change overlapCoordinate j j j = 1
    simp [overlapCoordinate, coordinate_self]
  rw [hu]
  simp

instance nativeι_self_iso (j : Coordinate) : IsIso (nativeι j j) := by
  have hr : Set.range (nativeι j j).hom.base = Set.univ := by
    change Set.range (affineMap (PointedMonoidLocalization.of
      (Submonoid.powers (coordinate j j)))).hom.base = Set.univ
    rw [PointedMonoidScheme.principal_range, coordinate_self, basicOpen_one]
  let : Epi (nativeι j j).hom.base := (TopCat.epi_iff_surjective _).mpr
    (Set.range_eq_univ.mp hr)
  exact SheafedSpace.IsOpenImmersion.to_iso _

/-- The full six-chart native band-sheaf gluing datum. -/
def geometryGlueData : SheafedSpace.GlueData BandCat where
  J := Coordinate
  U := nativeChart
  V ij := nativeOverlap ij.1 ij.2
  f := nativeι
  t j k := BandSpace.toBand.map (transitionMap j k)
  t_id j := by
    change BandSpace.toBand.map (BandScheme.specMap (transition j j)) = _
    rw [transition_self, BandScheme.specMap_id, BandSpace.toBand.map_id]
    rfl
  t' := nativeRotation
  t_fac := nativeRotation_fac
  cocycle := nativeRotation_cocycle
  f_open := nativeι_open

/-- The actual band space obtained by gluing the six normalized charts. -/
def geometry : BandSpace.Space := BandSpace.glue geometryGlueData

/-- Each affine chart is an open subspace of the glued object. -/
def geometryChart (j : Coordinate) : chartSpace j ⟶ geometry :=
  BandSpace.glueι geometryGlueData j

instance geometryChart_open (j : Coordinate) : BandSpace.IsOpenImmersion (geometryChart j) :=
  BandSpace.glueι_open geometryGlueData j

/-- Local affineness is proved from the actual jointly covering chart maps. -/
def geometryScheme : BandSpace.Scheme := BandSpace.Scheme.glued geometryGlueData
  (fun j => BandSpace.locallyAffine_affine (BandCat.of (Algebra j)))

theorem geometryChart_covers (x : geometry.toMonoid) :
    ∃ j p, (geometryChart j).hom.hom.base p = x :=
  BandSpace.glueι_jointly_surjective geometryGlueData x

/-- The actual pair overlap is the pullback of its chart maps into the glued scheme. -/
def geometryOverlapIsLimit (j k : Coordinate) :=
  BandSpace.gluePullbackIsLimit geometryGlueData j k

/-- Geometric affine recovery followed by the independently presented chart points. -/
def geometricPointEquiv (j : Coordinate) (B : Type) [CommMonoidWithZero B]
    [NullRelation B] [Band B] : (BandScheme.affine B ⟶ chartSpace j) ≃ Chart j B :=
  BandScheme.affineHomEquiv.symm.trans (homEquiv j)

/-- Factorization through a chart overlap requires exactly its inverted denominator. -/
theorem factors_overlap_iff (j k : Coordinate) {B : Type} [CommMonoidWithZero B]
    [NullRelation B] [Band B] (f : BandScheme.affine B ⟶ chartSpace j) :
    (∃ g : BandScheme.affine B ⟶ overlapSpace j k, g ≫ overlapι j k = f) ↔
      IsUnit ((geometricPointEquiv j B f).val k) := by
  constructor
  · rintro ⟨g, hg⟩
    have he : (BandScheme.globalHom g).comp (BandLocalization.unit _) = BandScheme.globalHom f := by
      apply BandScheme.affineHomEquiv.injective
      change BandScheme.specMap _ = BandScheme.specMap _
      rw [BandScheme.specMap_comp, BandScheme.specMap_globalHom, BandScheme.specMap_globalHom]
      exact hg
    have hu := (overlapHomEquiv j k (BandScheme.globalHom g)).property
    change IsUnit (((BandScheme.globalHom g).comp (BandLocalization.unit _)) (coordinate j k)) at hu
    rw [he] at hu
    exact hu
  · intro hu
    let a := (overlapHomEquiv j k).symm ⟨geometricPointEquiv j B f, hu⟩
    refine ⟨BandScheme.specMap a, ?_⟩
    change BandScheme.specMap a ≫ BandScheme.specMap _ = f
    rw [← BandScheme.specMap_comp, ← BandScheme.specMap_globalHom f]
    congr 1
    apply (homEquiv j).injective
    apply Subtype.ext
    funext i
    exact overlapHomEquiv_symm_coordinate j k _ i

/-- Global band sections of a chart recover the independently graded degree-zero
part; the full homogeneous localization retains its separate invertible scale. -/
def globalDegreeZeroIso (j : Coordinate) :
    (BandSpace.affineEnrichment (Algebra j)).obj ⊤ ≅
      BandCat.of (PluckerHomogeneous.DegreeZero j) :=
  (BandScheme.globalIso (Algebra j)) ≪≫
    BandCat.isoOfMulEquiv (PluckerHomogeneous.degreeZeroEquiv j)
      (fun _ h => (PluckerHomogeneous.toDegreeZero j).map_null h)
      (fun _ h => (PluckerHomogeneous.fromDegreeZero j).map_null h)

/-- Recovery of a geometric ratio transition is the original localized band map. -/
@[simp] theorem recover_transition (j k : Coordinate) :
    BandScheme.globalHom (transitionMap j k) = transition j k :=
  BandScheme.globalHom_specMap _

/-- Coordinate ratios hold on global sections of the actual overlap spaces. -/
theorem recovered_ratio (j k i : Coordinate) :
    BandScheme.globalHom (transitionMap j k) (overlapCoordinate k j i) =
      overlapCoordinate j k i *
        (↑(overlapHomEquiv j k (Hom.id _)).property.unit⁻¹ : OverlapAlgebra j k) := by
  rw [recover_transition, transition_coordinate]

/-- Local overlap sections recover the independently generated positive carrier. -/
def positiveOverlapSectionsIso (j k : Coordinate) :
    (BandSpace.affineEnrichment (OverlapAlgebra j k)).obj ⊤ ≅
      BandCat.of (PositivePluckerCharts.OverlapCarrier j k) :=
  BandScheme.globalIso _ ≪≫ {
    hom := PositivePluckerCharts.overlapFromBand j k
    inv := PositivePluckerCharts.overlapToBand j k
    hom_inv_id := PositivePluckerCharts.overlap_to_from j k
    inv_hom_id := PositivePluckerCharts.overlap_from_to j k }

/-- This local comparison reflects exact finite nullity, not its fusion closure. -/
theorem positiveOverlapSections_null_iff (j k : Coordinate)
    (s : Multiset ((BandSpace.affineEnrichment (OverlapAlgebra j k)).obj ⊤)) :
    IsNull s ↔ IsNull (s.map (positiveOverlapSectionsIso j k).hom) :=
  BandCat.null_iff_iso _ _

/-- The ratio map defined by the independent positive presentation's point property. -/
def positiveTransition (j k : Coordinate) :
    Hom (PositivePluckerCharts.OverlapCarrier k j) (PositivePluckerCharts.OverlapCarrier j k) :=
  (PositivePluckerCharts.overlapBandHomEquiv k j).symm
    (overlapPointEquiv j k (PositivePluckerCharts.overlapBandHomEquiv j k (Hom.id _)))

/-- The two independent local ratio constructions commute with their comparison. -/
theorem positive_transition_comparison (j k : Coordinate) :
    (PositivePluckerCharts.overlapToBand j k).comp (positiveTransition j k) =
      (transition j k).comp (PositivePluckerCharts.overlapToBand k j) := by
  apply (PositivePluckerCharts.overlapBandHomEquiv k j).injective
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change PositivePluckerCharts.overlapToBand j k
    (positiveTransition j k (PositivePluckerCharts.overlapCoordinate k j i)) = _
  rw [positiveTransition, PositivePluckerCharts.overlapBandHomEquiv_symm_coordinate]
  change PositivePluckerCharts.overlapToBand j k
    (((PositivePluckerCharts.overlapBandHomEquiv j k (Hom.id _)).val.rechart k
      (PositivePluckerCharts.overlapBandHomEquiv j k (Hom.id _)).property).val i) = _
  have h := Chart.rechart_map
    (PositivePluckerCharts.overlapBandHomEquiv j k (Hom.id _)).val k
    (PositivePluckerCharts.overlapBandHomEquiv j k (Hom.id _)).property
    (PositivePluckerCharts.overlapToBand j k)
  have he := congrArg (fun q => q.val i) h
  apply he.trans
  have hp : (PositivePluckerCharts.overlapBandHomEquiv j k (Hom.id _)).val.map
      (PositivePluckerCharts.overlapToBand j k) = (overlapHomEquiv j k (Hom.id _)).val := by
    apply Subtype.ext
    funext a
    exact PositivePluckerCharts.overlapToBand_coordinate j k a
  simp only [hp]
  change _ = transition j k (PositivePluckerCharts.overlapToBand k j
    (PositivePluckerCharts.overlapCoordinate k j i))
  rw [PositivePluckerCharts.overlapToBand_coordinate, transition_coordinate]
  rfl

/-- Universal-ring coefficient maps commute with the recovered local transition.
This is a local diagram; it does not identify ordinary and m-spectra. -/
theorem ring_transition_comparison (j k : Coordinate) (a : OverlapAlgebra k j) :
    UniversalRing.map (transition j k) (UniversalRing.unit _ a) =
      UniversalRing.unit _ (BandScheme.globalHom (transitionMap j k) a) := by
  rw [recover_transition, UniversalRing.map_unit]

/-- Independent positive presentation comparison commutes with principal restriction. -/
theorem positive_restriction_comparison (j k : Coordinate) :
    (PositivePluckerCharts.overlapToBand j k).comp (PositivePluckerCharts.overlapUnit j k) =
      (BandLocalization.unit (Submonoid.powers (coordinate j k))).comp
        (PositivePresentation.toBand (relations j)) := by
  apply (PositivePluckerCharts.bandHomEquiv j).injective
  apply Subtype.ext
  funext i
  exact PositivePluckerCharts.overlapToBand_coordinate j k i

/-- The order on the independently presented positive overlap is reflected locally. -/
theorem positive_overlap_order_reflection (j k : Coordinate)
    (x y : (PositivePluckerCharts.overlapOrdered j k).Ambient) :
    (PositivePluckerCharts.overlapToPositive j k).ambient x ≤
      (PositivePluckerCharts.overlapToPositive j k).ambient y ↔ x ≤ y := by
  constructor
  · intro h
    have hn := (PositivePluckerCharts.overlapFromPositive j k).monotone h
    have he := PositivePluckerCharts.overlap_from_to_positive j k
    have hx := congrArg (fun f => f.ambient x) he
    have hy := congrArg (fun f => f.ambient y) he
    change (PositivePluckerCharts.overlapFromPositive j k).ambient
      ((PositivePluckerCharts.overlapToPositive j k).ambient x) = x at hx
    change (PositivePluckerCharts.overlapFromPositive j k).ambient
      ((PositivePluckerCharts.overlapToPositive j k).ambient y) = y at hy
    rw [hx, hy] at hn
    exact hn
  · intro h
    exact (PositivePluckerCharts.overlapToPositive j k).monotone h

/-- Principal section restriction and independent universal-ring localization commute. -/
theorem ring_restriction_comparison (j k : Coordinate) (a : Algebra j) :
    UniversalRing.map (BandLocalization.unit (Submonoid.powers (coordinate j k)))
      (UniversalRing.unit _ a) =
    UniversalRing.unit _ (BandScheme.globalHom (overlapι j k) a) := by
  change _ = UniversalRing.unit _ (BandScheme.globalHom (BandScheme.specMap _) a)
  rw [BandScheme.globalHom_specMap, UniversalRing.map_unit]

/-- A chart represents coefficients in any universe after explicit common-universe lifts. -/
def liftedGeometricPointEquiv (j : Coordinate) (B : Type u) [CommMonoidWithZero B]
    [NullRelation B] [Band B] :
    (BandScheme.affine (BandUniverse.Lift.{u,0} B) ⟶
      BandScheme.affine (BandUniverse.Lift.{0,u} (Algebra j))) ≃ Chart j B :=
  BandUniverse.affineHomEquiv.symm.trans (homEquiv j)

/-- Global recovery of a higher-universe chart map returns every original coordinate. -/
theorem lifted_coordinate_recovery (j : Coordinate) {B : Type u} [CommMonoidWithZero B]
    [NullRelation B] [Band B] (q : Chart j B) (i : Coordinate) :
    BandUniverse.down (BandScheme.globalHom
      ((liftedGeometricPointEquiv j B).symm q) (BandUniverse.up (coordinate j i))) = q.val i := by
  change BandUniverse.down (BandScheme.globalHom
    (BandUniverse.affineHomEquiv ((homEquiv j).symm q)) (BandUniverse.up (coordinate j i))) = _
  rw [BandUniverse.recover_affine, homEquiv_symm_coordinate]

/-- Coefficient change between independent universes commutes with the intrinsic
chart maps in their common maximum universe. -/
theorem lifted_chart_natural (j : Coordinate) {B : Type u} {C : Type v}
    [CommMonoidWithZero B] [NullRelation B] [Band B]
    [CommMonoidWithZero C] [NullRelation C] [Band C] (q : Chart j B) (f : Hom B C) :
    BandScheme.specMap (BandUniverse.map ((homEquiv j).symm (q.map f)) :
      Hom (BandUniverse.Lift.{0,max u v} (Algebra j)) (BandUniverse.Lift.{v,u} C)) =
    BandScheme.specMap (BandUniverse.map f :
      Hom (BandUniverse.Lift.{u,v} B) (BandUniverse.Lift.{v,u} C)) ≫
    BandScheme.specMap (BandUniverse.map ((homEquiv j).symm q)) := by
  have he : (homEquiv j).symm (q.map f) = f.comp ((homEquiv j).symm q) := by
    apply (homEquiv j).injective
    rw [Equiv.apply_symm_apply, homEquiv_natural, Equiv.apply_symm_apply]
  rw [he]
  exact BandUniverse.affine_comp _ _

/-- Principal sections in the original chart compare with the independent
positive overlap, rather than merely with global sections of a separate chart. -/
def positivePrincipalSectionsIso (j k : Coordinate) :
    BandCat.of (Sections (Algebra j) (principalOpen (Algebra j) (coordinate j k))) ≅
      BandCat.of (PositivePluckerCharts.OverlapCarrier j k) :=
  BandScheme.principalIso _ _ ≪≫ {
    hom := PositivePluckerCharts.overlapFromBand j k
    inv := PositivePluckerCharts.overlapToBand j k
    hom_inv_id := PositivePluckerCharts.overlap_to_from j k
    inv_hom_id := PositivePluckerCharts.overlap_from_to j k }

/-- Stalk comparison uses the actual native stalk map of the independent local comparison. -/
theorem positive_stalk_comparison (j k : Coordinate)
    (q : Prime (OverlapAlgebra j k))
    (x : BandSpace.Stalk (BandSpace.affineEnrichment (PositivePluckerCharts.OverlapCarrier j k))
      (comap (PositivePluckerCharts.overlapToBand j k).toMonoidWithZeroHom q)) :
    BandScheme.stalkEquiv _ q
      ((BandScheme.specMap (PositivePluckerCharts.overlapToBand j k)).toMap.stalkMap q x) =
    BandScheme.primeMapHom (PositivePluckerCharts.overlapToBand j k) q
      (BandScheme.stalkEquiv _ _ x) := BandScheme.specMap_stalk _ _ _

/-- The independent order-equation ring equivalence acts on every coefficient. -/
theorem positive_overlap_ring_unit (j k : Coordinate)
    (a : PositivePluckerCharts.OverlapCarrier j k) :
    PositivePluckerCharts.overlapRingEquiv j k
      (OrderedBlueprint.RingExtension.unitCoeff _ a) =
        UniversalRing.unit _ (PositivePluckerCharts.overlapToBand j k a) := by
  change OrderedBlueprint.RingExtension.positiveRingEquiv _
    (OrderedBlueprint.RingExtension.map (PositivePluckerCharts.overlapToPositive j k)
      (OrderedBlueprint.RingExtension.unitCoeff _ a)) = _
  rw [OrderedBlueprint.RingExtension.map_unit, OrderedBlueprint.RingExtension.positiveRingEquiv_unit]
  rfl

/-- Independent order-equation and universal-ring ratio maps commute locally. -/
theorem positive_ring_transition_diagram (j k : Coordinate) :
    (PositivePluckerCharts.overlapRingEquiv j k).toRingHom.comp
      (OrderedBlueprint.RingExtension.map (show OrderedBlueprint.Hom
        (PositivePluckerCharts.overlapOrdered k j) (PositivePluckerCharts.overlapOrdered j k) from
          OrderedBlueprint.positiveMap (positiveTransition j k))) =
    (UniversalRing.map (BandScheme.globalHom (transitionMap j k))).comp
      (PositivePluckerCharts.overlapRingEquiv k j).toRingHom := by
  apply OrderedBlueprint.RingExtension.hom_ext (A := PositivePluckerCharts.overlapOrdered k j) (R := UniversalRing.Extension (OverlapAlgebra j k))
  intro a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    OrderedBlueprint.RingExtension.map_unit, positive_overlap_ring_unit,
    recover_transition, UniversalRing.map_unit]
  exact congrArg (UniversalRing.unit _) (congrArg (fun f => f a) (positive_transition_comparison j k))

/-- The independent chart ring comparison acts on arbitrary coefficients. -/
theorem positive_chart_ring_unit (j : Coordinate) (a : PositivePluckerCharts.Algebra j) :
    PositivePresentation.ringEquiv (relations j)
      (OrderedBlueprint.RingExtension.unitCoeff _ a) =
        UniversalRing.unit _ (PositivePresentation.toBand (relations j) a) := by
  change OrderedBlueprint.RingExtension.positiveRingEquiv _
    (OrderedBlueprint.RingExtension.map (PositivePresentation.toPositive (relations j))
      (OrderedBlueprint.RingExtension.unitCoeff _ a)) = _
  rw [OrderedBlueprint.RingExtension.map_unit, OrderedBlueprint.RingExtension.positiveRingEquiv_unit]
  rfl

/-- The independent ring comparison commutes with principal restriction locally. -/
theorem positive_ring_restriction_diagram (j k : Coordinate) :
    (PositivePluckerCharts.overlapRingEquiv j k).toRingHom.comp
      (OrderedBlueprint.RingExtension.map (show OrderedBlueprint.Hom
        (PositivePluckerCharts.ordered j) (PositivePluckerCharts.overlapOrdered j k) from
          OrderedBlueprint.positiveMap (PositivePluckerCharts.overlapUnit j k))) =
    (UniversalRing.map (BandScheme.globalHom (overlapι j k))).comp
      (PositivePresentation.ringEquiv (relations j)).toRingHom := by
  apply OrderedBlueprint.RingExtension.hom_ext (A := PositivePluckerCharts.ordered j)
    (R := UniversalRing.Extension (OverlapAlgebra j k))
  intro a
  change PositivePluckerCharts.overlapRingEquiv j k
    (OrderedBlueprint.RingExtension.map _ (OrderedBlueprint.RingExtension.unitCoeff _ a)) =
    UniversalRing.map (BandScheme.globalHom (overlapι j k))
      (PositivePresentation.ringEquiv (relations j) (OrderedBlueprint.RingExtension.unitCoeff _ a))
  rw [OrderedBlueprint.RingExtension.map_unit, positive_overlap_ring_unit,
    positive_chart_ring_unit, UniversalRing.map_unit]
  change UniversalRing.unit _ ((PositivePluckerCharts.overlapToBand j k)
    (PositivePluckerCharts.overlapUnit j k a)) =
    UniversalRing.unit _ (BandScheme.globalHom (BandScheme.specMap _)
      (PositivePresentation.toBand (relations j) a))
  rw [BandScheme.globalHom_specMap]
  exact congrArg (UniversalRing.unit _) (congrArg (fun f => f a) (positive_restriction_comparison j k))

end Applications.Matroid.PluckerCharts

namespace Applications.Matroid.PluckerCharts.Lifted

def chartSpace (j : Coordinate) : BandSpace.Space.{u} := BandScheme.affine (BandUniverse.Lift.{0,u} (Algebra j))
def overlapSpace (j k : Coordinate) : BandSpace.Space.{u} := BandScheme.affine (BandUniverse.Lift.{0,u} (OverlapAlgebra j k))
def overlapι (j k : Coordinate) : overlapSpace.{u} j k ⟶ chartSpace.{u} j :=
  BandScheme.specMap (BandUniverse.map (BandLocalization.unit _))
instance overlapι_open (j k : Coordinate) : BandSpace.IsOpenImmersion (overlapι.{u} j k) :=
  BandUniverse.liftedPrincipal_open (coordinate j k)
def transitionMap (j k : Coordinate) : overlapSpace.{u} j k ⟶ overlapSpace.{u} k j :=
  BandScheme.specMap (BandUniverse.map (transition j k))
def transitionIso (j k : Coordinate) : overlapSpace.{u} j k ≅ overlapSpace.{u} k j where
  hom := transitionMap j k
  inv := transitionMap k j
  hom_inv_id := by
    change BandScheme.specMap _ ≫ BandScheme.specMap _ = _
    rw [← BandScheme.specMap_comp, ← BandUniverse.map_comp, transition_inverse,
      BandUniverse.map_id, BandScheme.specMap_id]
    rfl
  inv_hom_id := by
    change BandScheme.specMap _ ≫ BandScheme.specMap _ = _
    rw [← BandScheme.specMap_comp, ← BandUniverse.map_comp, transition_inverse,
      BandUniverse.map_id, BandScheme.specMap_id]
    rfl

def tripleSpace (j k l : Coordinate) : BandSpace.Space.{u} :=
  BandScheme.affine (BandUniverse.Lift.{0,u} (TripleAlgebra j k l))
def tripleLeft (j k l : Coordinate) : tripleSpace.{u} j k l ⟶ overlapSpace.{u} j k :=
  BandScheme.specMap (BandUniverse.map (pairToTriple j k l))
def tripleRight (j k l : Coordinate) : tripleSpace.{u} j k l ⟶ overlapSpace.{u} j l :=
  BandScheme.specMap (BandUniverse.map (otherPairToTriple j k l))
instance tripleLeft_open (j k l : Coordinate) : BandSpace.IsOpenImmersion (tripleLeft.{u} j k l) :=
  BandUniverse.liftedPrincipal_open (overlapCoordinate j k l)
def tripleTransitionMap (j k l : Coordinate) : tripleSpace.{u} j k l ⟶ tripleSpace.{u} k l j :=
  BandScheme.specMap (BandUniverse.map (tripleTransition j k l))

theorem geometric_transition_restriction (j k l : Coordinate) :
    tripleTransitionMap.{u} j k l ≫ tripleRight k l j = tripleLeft j k l ≫ transitionMap j k := by
  change BandScheme.specMap _ ≫ BandScheme.specMap _ = BandScheme.specMap _ ≫ BandScheme.specMap _
  rw [← BandScheme.specMap_comp, ← BandScheme.specMap_comp, ← BandUniverse.map_comp,
    ← BandUniverse.map_comp, transition_restriction]

theorem geometric_triple_cocycle (j k l : Coordinate) :
    tripleTransitionMap.{u} j k l ≫ tripleTransitionMap k l j ≫ tripleTransitionMap l j k = 𝟙 _ := by
  change BandScheme.specMap _ ≫ BandScheme.specMap _ ≫ BandScheme.specMap _ = _
  rw [← BandScheme.specMap_comp, ← BandScheme.specMap_comp,
    ← BandUniverse.map_comp, ← BandUniverse.map_comp,
    ← Hom.comp_assoc, tripleTransition_cocycle, BandUniverse.map_id, BandScheme.specMap_id]
  rfl

theorem triple_square (j k l : Coordinate) :
    tripleLeft.{u} j k l ≫ overlapι j k = tripleRight j k l ≫ overlapι j l := by
  have he : (pairToTriple j k l).comp (BandLocalization.unit (Submonoid.powers (coordinate j k))) =
      (otherPairToTriple j k l).comp (BandLocalization.unit (Submonoid.powers (coordinate j l))) := by
    apply BandScheme.affineHomEquiv.injective
    change BandScheme.specMap _ = BandScheme.specMap _
    rw [BandScheme.specMap_comp, BandScheme.specMap_comp]
    exact PluckerCharts.triple_square j k l
  change BandScheme.specMap _ ≫ BandScheme.specMap _ = BandScheme.specMap _ ≫ BandScheme.specMap _
  rw [← BandScheme.specMap_comp, ← BandScheme.specMap_comp,
    ← BandUniverse.map_comp, ← BandUniverse.map_comp, he]

theorem triple_range (j k l : Coordinate) :
    Set.range (tripleLeft.{u} j k l).hom.hom.base =
      (overlapι j k).hom.hom.base ⁻¹' Set.range (overlapι j l).hom.hom.base := by
  change Set.range (BandScheme.specMap (BandUniverse.map (BandLocalization.unit
      (Submonoid.powers (overlapCoordinate j k l))) :
      Hom (BandUniverse.Lift.{0,u} (OverlapAlgebra j k)) (BandUniverse.Lift.{0,u} (TripleAlgebra j k l)))).hom.hom.base =
    (overlapι j k).hom.hom.base ⁻¹' Set.range (BandScheme.specMap (BandUniverse.map
      (BandLocalization.unit (Submonoid.powers (coordinate j l))) :
      Hom (BandUniverse.Lift.{0,u} (Algebra j)) (BandUniverse.Lift.{0,u} (OverlapAlgebra j l)))).hom.hom.base
  rw [BandUniverse.liftedPrincipal_range, BandUniverse.liftedPrincipal_range]
  rfl

def triplePullbackIsLimit (j k l : Coordinate) :
    IsLimit (PullbackCone.mk (tripleLeft.{u} j k l) (tripleRight.{u} j k l) (triple_square.{u} j k l)) :=
  BandSpace.openPullbackIsLimit _ _ _ _ (triple_square.{u} j k l) (triple_range.{u} j k l)

/-- The equivalent native band-sheaf chart. -/
def nativeChart (j : Coordinate) := BandSpace.toBand.obj (chartSpace.{u} j)
def nativeOverlap (j k : Coordinate) := BandSpace.toBand.obj (overlapSpace.{u} j k)
def nativeι (j k : Coordinate) : nativeOverlap.{u} j k ⟶ nativeChart.{u} j :=
  BandSpace.toBand.map (overlapι.{u} j k)

instance nativeι_open (j k : Coordinate) : SheafedSpace.IsOpenImmersion (nativeι.{u} j k) :=
  overlapι_open.{u} j k

/-- Triple localization also represents the pullback in native band sheaves. -/
def nativeTripleIsLimit (j k l : Coordinate) :
    IsLimit (PullbackCone.mk (BandSpace.toBand.map (tripleLeft.{u} j k l))
      (BandSpace.toBand.map (tripleRight.{u} j k l))
      (congrArg (fun f => BandSpace.toBand.map f) (triple_square.{u} j k l))) := by
  letI : SheafedSpace.IsOpenImmersion (tripleLeft.{u} j k l).toMap.toBand := tripleLeft_open.{u} j k l
  letI : SheafedSpace.IsOpenImmersion (overlapι.{u} j l).toMap.toBand := overlapι_open.{u} j l
  exact BandSpace.nativeOpenPullbackIsLimit _ _ _ _
    (congrArg (fun f => BandSpace.toBand.map f) (triple_square.{u} j k l)) (triple_range.{u} j k l)

/-- Comparison with the canonical native pullback used by gluing. -/
def nativeTripleIso (j k l : Coordinate) :
    BandSpace.toBand.obj (tripleSpace.{u} j k l) ≅ pullback (nativeι.{u} j k) (nativeι.{u} j l) :=
  (nativeTripleIsLimit.{u} j k l).conePointUniqueUpToIso (pullback.isLimit _ _)

@[reassoc (attr := simp)] theorem nativeTripleIso_fst (j k l : Coordinate) :
    (nativeTripleIso.{u} j k l).hom ≫ pullback.fst _ _ = BandSpace.toBand.map (tripleLeft.{u} j k l) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left

@[reassoc (attr := simp)] theorem nativeTripleIso_snd (j k l : Coordinate) :
    (nativeTripleIso.{u} j k l).hom ≫ pullback.snd _ _ = BandSpace.toBand.map (tripleRight.{u} j k l) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right

/-- Rotation transported to the canonical pullbacks; it is still the checked
localized ratio map between the specified triple bands. -/
def nativeRotation (j k l : Coordinate) :
    pullback (nativeι.{u} j k) (nativeι.{u} j l) ⟶ pullback (nativeι.{u} k l) (nativeι.{u} k j) :=
  (nativeTripleIso.{u} j k l).inv ≫ BandSpace.toBand.map (tripleTransitionMap.{u} j k l) ≫
    (nativeTripleIso.{u} k l j).hom

theorem nativeRotation_fac (j k l : Coordinate) :
    nativeRotation.{u} j k l ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ BandSpace.toBand.map (transitionMap.{u} j k) := by
  apply (cancel_epi (nativeTripleIso.{u} j k l).hom).mp
  simp only [nativeRotation, Iso.hom_inv_id_assoc, Category.assoc, nativeTripleIso_snd,
    nativeTripleIso_fst_assoc]
  exact congrArg (fun f => BandSpace.toBand.map f) (geometric_transition_restriction.{u} j k l)

theorem nativeRotation_cocycle (j k l : Coordinate) :
    nativeRotation.{u} j k l ≫ nativeRotation.{u} k l j ≫ nativeRotation.{u} l j k = 𝟙 _ := by
  apply (cancel_epi (nativeTripleIso.{u} j k l).hom).mp
  simp only [nativeRotation, Iso.hom_inv_id_assoc, Category.assoc, Category.comp_id]
  have h := congrArg (fun f => BandSpace.toBand.map f) (geometric_triple_cocycle.{u} j k l)
  change BandSpace.toBand.map (tripleTransitionMap.{u} j k l) ≫
    BandSpace.toBand.map (tripleTransitionMap.{u} k l j) ≫
    BandSpace.toBand.map (tripleTransitionMap.{u} l j k) = 𝟙 _ at h
  rw [← Category.assoc, ← Category.assoc, Category.assoc _
    (BandSpace.toBand.map (tripleTransitionMap.{u} k l j)), h, Category.id_comp]


instance nativeι_self_iso (j : Coordinate) : IsIso (nativeι.{u} j j) := by
  have hr : Set.range (nativeι.{u} j j).hom.base = Set.univ := by
    change Set.range (BandScheme.specMap (BandUniverse.map
      (BandLocalization.unit (Submonoid.powers (coordinate j j))) :
      Hom (BandUniverse.Lift.{0,u} (Algebra j)) (BandUniverse.Lift.{0,u} (OverlapAlgebra j j)))).hom.hom.base = _
    rw [BandUniverse.liftedPrincipal_range, coordinate_self, map_one, basicOpen_one]
  let : Epi (nativeι.{u} j j).hom.base := (TopCat.epi_iff_surjective _).mpr (Set.range_eq_univ.mp hr)
  exact SheafedSpace.IsOpenImmersion.to_iso _

def geometryGlueData : SheafedSpace.GlueData BandCat.{u} where
  J := ULift.{u} Coordinate
  U j := nativeChart j.down
  V ij := nativeOverlap ij.1.down ij.2.down
  f j k := nativeι j.down k.down
  t j k := BandSpace.toBand.map (transitionMap j.down k.down)
  t_id j := by
    change BandSpace.toBand.map (BandScheme.specMap (BandUniverse.map (transition j.down j.down))) = _
    rw [transition_self, BandUniverse.map_id, BandScheme.specMap_id, BandSpace.toBand.map_id]
    rfl
  t' j k l := nativeRotation j.down k.down l.down
  t_fac j k l := nativeRotation_fac j.down k.down l.down
  cocycle j k l := nativeRotation_cocycle j.down k.down l.down
  f_open j k := nativeι_open j.down k.down

def geometry : BandSpace.Space.{u} := BandSpace.glue geometryGlueData
def geometryChart (j : Coordinate) : chartSpace.{u} j ⟶ geometry.{u} :=
  BandSpace.glueι geometryGlueData (ULift.up j)
instance geometryChart_open (j : Coordinate) : BandSpace.IsOpenImmersion (geometryChart.{u} j) :=
  BandSpace.glueι_open geometryGlueData (ULift.up j)
def geometryScheme : BandSpace.Scheme.{u} := BandSpace.Scheme.glued geometryGlueData
  (fun j => BandSpace.locallyAffine_affine (BandCat.of (BandUniverse.Lift.{0,u} (Algebra j.down))))
theorem geometryChart_covers (x : geometry.{u}.toMonoid) :
    ∃ j p, (geometryChart j).hom.hom.base p = x := by
  obtain ⟨j, p, h⟩ := BandSpace.glueι_jointly_surjective geometryGlueData x
  exact ⟨j.down, p, h⟩
def geometryOverlapIsLimit (j k : Coordinate) :=
  BandSpace.gluePullbackIsLimit geometryGlueData.{u} (ULift.up j) (ULift.up k)
end Applications.Matroid.PluckerCharts.Lifted


namespace Applications.Matroid.PluckerCharts
class GeometryPresentation where
  chartBand : Coordinate → BandCat.{u}
  overlapBand : Coordinate → Coordinate → BandCat.{u}
  coordinate (j i : Coordinate) : chartBand j
  chartEquiv (j : Coordinate) {B : BandCat.{u}} : (chartBand j ⟶ B) ≃ Chart j B
  chartEquiv_coordinate (j : Coordinate) {B : BandCat.{u}} (f : chartBand j ⟶ B) (i : Coordinate) :
    (chartEquiv j f).val i = f (coordinate j i)
  overlapUnit (j k : Coordinate) : chartBand j ⟶ overlapBand j k
  transition (j k : Coordinate) : overlapBand k j ⟶ overlapBand j k
  overlapEquiv (j k : Coordinate) {B : BandCat.{u}} : (overlapBand j k ⟶ B) ≃ OverlapPoint j k B
  overlapEquiv_chart (j k : Coordinate) {B : BandCat.{u}} (f : overlapBand j k ⟶ B) :
    chartEquiv j (overlapUnit j k ≫ f) = (overlapEquiv j k f).val
  overlapEquiv_transition (j k : Coordinate) {B : BandCat.{u}} (f : overlapBand j k ⟶ B) :
    overlapEquiv k j (transition j k ≫ f) = overlapPointEquiv j k (overlapEquiv j k f)
  scheme : BandSpace.Scheme.{u}
  chart (j : Coordinate) : BandScheme.affine (chartBand j) ⟶ scheme.space
  chart_open (j : Coordinate) : BandSpace.IsOpenImmersion (chart j)
  chart_covers (x : scheme.space.toMonoid) : ∃ j p, (chart j).hom.hom.base p = x
  overlap_comm (j k : Coordinate) : BandScheme.specMap (overlapUnit j k) ≫ chart j =
    (BandScheme.specMap (transition j k) ≫ BandScheme.specMap (overlapUnit k j)) ≫ chart k
  overlap_limit (j k : Coordinate) : IsLimit (PullbackCone.mk
    (BandScheme.specMap (overlapUnit j k))
    (BandScheme.specMap (transition j k) ≫ BandScheme.specMap (overlapUnit k j)) (overlap_comm j k))

instance (priority := 1100) originalPresentation : GeometryPresentation.{0} where
  chartBand j := BandCat.of (Algebra j)
  overlapBand j k := BandCat.of (OverlapAlgebra j k)
  coordinate := coordinate
  chartEquiv j := homEquiv j
  chartEquiv_coordinate _ {_} _ _ := rfl
  overlapUnit j k := BandLocalization.unit _
  transition := transition
  overlapEquiv j k := overlapHomEquiv j k
  overlapEquiv_chart _ _ {_} _ := rfl
  overlapEquiv_transition j k {_} f := transition_evaluation j k f
  scheme := geometryScheme
  chart := geometryChart
  chart_open := geometryChart_open
  chart_covers := geometryChart_covers
  overlap_comm j k := by
    apply BandSpace.toBand.map_injective
    exact (geometryGlueData.toGlueData.glue_condition j k).symm
  overlap_limit j k := geometryOverlapIsLimit j k

instance (priority := 100) liftedPresentation : GeometryPresentation.{u} where
  chartBand j := BandCat.of (BandUniverse.Lift.{0,u} (Algebra j))
  overlapBand j k := BandCat.of (BandUniverse.Lift.{0,u} (OverlapAlgebra j k))
  coordinate j i := BandUniverse.up (coordinate j i)
  chartEquiv j := BandUniverse.homFromLiftEquiv.trans (homEquiv j)
  chartEquiv_coordinate _ {_} _ _ := rfl
  overlapUnit j k := BandUniverse.map (BandLocalization.unit _)
  transition j k := BandUniverse.map (transition j k)
  overlapEquiv j k := BandUniverse.homFromLiftEquiv.trans (overlapHomEquiv j k)
  overlapEquiv_chart _ _ {_} _ := rfl
  overlapEquiv_transition j k {_} f := transition_evaluation j k (f.comp BandUniverse.up)
  scheme := Lifted.geometryScheme
  chart := Lifted.geometryChart
  chart_open := Lifted.geometryChart_open
  chart_covers := Lifted.geometryChart_covers
  overlap_comm j k := by
    apply BandSpace.toBand.map_injective
    exact (Lifted.geometryGlueData.{u}.toGlueData.glue_condition (ULift.up j) (ULift.up k)).symm
  overlap_limit j k := Lifted.geometryOverlapIsLimit j k
end Applications.Matroid.PluckerCharts

namespace Applications.Matroid.PluckerCharts.GeometryPresentation
variable (G : GeometryPresentation.{u})
def chartPoint (j : Coordinate) {B : BandCat.{u}} (f : G.chartBand j ⟶ B) : Chart j B :=
  ⟨fun i => f (G.coordinate j i), by
    have he : (fun i => f (G.coordinate j i)) = (G.chartEquiv j f).val := by
      funext i
      exact (G.chartEquiv_coordinate j f i).symm
    rw [he]
    exact (G.chartEquiv j f).property⟩
theorem chartPoint_eq (j : Coordinate) {B : BandCat.{u}} (f : G.chartBand j ⟶ B) :
    G.chartPoint j f = G.chartEquiv j f := by
  apply Subtype.ext
  funext i
  exact (G.chartEquiv_coordinate j f i).symm

def homEquiv (j : Coordinate) {B : BandCat.{u}} : (G.chartBand j ⟶ B) ≃ Chart j B where
  toFun := G.chartPoint j
  invFun := (G.chartEquiv j).symm
  left_inv f := by rw [G.chartPoint_eq, Equiv.symm_apply_apply]
  right_inv q := by rw [G.chartPoint_eq, Equiv.apply_symm_apply]

theorem homEquiv_symm_coordinate (j : Coordinate) {B : BandCat.{u}} (q : Chart j B) (i : Coordinate) :
    (G.homEquiv j).symm q (G.coordinate j i) = q.val i :=
  congrArg (fun p : Chart j B => p.val i) ((G.homEquiv j).apply_symm_apply q)

def overlapPoint (j k : Coordinate) {B : BandCat.{u}} (f : G.overlapBand j k ⟶ B) : OverlapPoint j k B :=
  ⟨G.homEquiv j (G.overlapUnit j k ≫ f), by
    have he : G.homEquiv j (G.overlapUnit j k ≫ f) = (G.overlapEquiv j k f).val :=
      (G.chartPoint_eq j _).trans (G.overlapEquiv_chart j k f)
    rw [he]
    exact (G.overlapEquiv j k f).property⟩
theorem overlapPoint_eq (j k : Coordinate) {B : BandCat.{u}} (f : G.overlapBand j k ⟶ B) :
    G.overlapPoint j k f = G.overlapEquiv j k f := by
  apply Subtype.ext
  exact (G.chartPoint_eq j _).trans (G.overlapEquiv_chart j k f)
def overlapHomEquiv (j k : Coordinate) {B : BandCat.{u}} :
    (G.overlapBand j k ⟶ B) ≃ OverlapPoint j k B where
  toFun := G.overlapPoint j k
  invFun := (G.overlapEquiv j k).symm
  left_inv f := by rw [G.overlapPoint_eq, Equiv.symm_apply_apply]
  right_inv q := by rw [G.overlapPoint_eq, Equiv.apply_symm_apply]
theorem transition_evaluation (j k : Coordinate) {B : BandCat.{u}} (f : G.overlapBand j k ⟶ B) :
    G.overlapHomEquiv k j (G.transition j k ≫ f) = overlapPointEquiv j k (G.overlapHomEquiv j k f) := by
  change G.overlapPoint k j _ = overlapPointEquiv j k (G.overlapPoint j k f)
  rw [G.overlapPoint_eq, G.overlapPoint_eq]
  exact G.overlapEquiv_transition j k f
end Applications.Matroid.PluckerCharts.GeometryPresentation
attribute [instance] Applications.Matroid.PluckerCharts.GeometryPresentation.chart_open
