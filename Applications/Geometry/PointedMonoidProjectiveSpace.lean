import Applications.Geometry.PointedMonoidProjectiveFan

/-! # Intrinsic charts for projective spaces over pointed monoids -/

noncomputable section
open CategoryTheory CategoryTheory.Limits PointedMonoidAlgebra
open PointedMonoidScheme.Scheme PointedMonoidSpectrum
open AlgebraicGeometry TopologicalSpace
universe u
namespace PointedMonoidProjectiveSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open PointedMonoidProjectiveFan
variable (ι : Type u) [Fintype ι]

/-- The affine spectrum of an exponent monoid. For nonempty `I` this represents
a projective chart intersection; the empty index is only an auxiliary affine object. -/
abbrev intersection (I : Finset ι) : PointedMonoidScheme.Scheme.{u} :=
  affine (.of (Coordinates ι I))

/-- The actual morphism induced by inclusion of exponent monoids. -/
def restriction {I J : Finset ι} (h : I ⊆ J) : intersection ι J ⟶ intersection ι I :=
  affineMap (inclusion ι h)

@[simp] theorem restriction_refl (I : Finset ι) :
    restriction ι (Finset.Subset.refl I) = 𝟙 _ := by
  simp only [restriction, inclusion_refl]
  exact PointedMonoidScheme.Scheme.Hom.ext PointedMonoidSheaf.affineMap_id

@[simp] theorem restriction_comp {I J K : Finset ι} (h : I ⊆ J) (k : J ⊆ K) :
    restriction ι k ≫ restriction ι h = restriction ι (h.trans k) := by
  rw [restriction, restriction, ← affineMap_comp]
  change affineMap (A := .of (Coordinates ι I)) (B := .of (Coordinates ι K))
    ((inclusion ι k).comp (inclusion ι h)) = _
  rw [inclusion_comp]
  rfl

@[reassoc (attr := simp)] theorem restriction_toHom_comp {I J K : Finset ι}
    (h : I ⊆ J) (k : J ⊆ K) :
    (restriction ι k).toHom ≫ (restriction ι h).toHom =
      (restriction ι (h.trans k)).toHom :=
  congrArg PointedMonoidScheme.Scheme.Hom.toHom (restriction_comp ι h k)

variable [DecidableEq ι]

/-- The overlap is isomorphic to the affine principal localization. -/
def affineLocalizationIso {I J : Finset ι} (h : I ⊆ J) (i : ι) (hi : i ∈ I) :
    intersection ι J ≅ affine (.of (Localization (Submonoid.powers (denominator ι I J i hi)))) :=
  spec.mapIso (localizationIso ι h i hi).op

/-- The chart restriction factors through its actual localization map. -/
theorem restriction_factor {I J : Finset ι} (h : I ⊆ J) (i : ι) (hi : i ∈ I) :
    restriction ι h = (affineLocalizationIso ι h i hi).hom ≫
      affineMap (PointedMonoidLocalization.of (Submonoid.powers (denominator ι I J i hi))) := by
  change affineMap (A := .of (Coordinates ι I)) (B := .of (Coordinates ι J))
    (inclusion ι h) =
    affineMap (A := .of (Localization (Submonoid.powers (denominator ι I J i hi))))
      (B := .of (Coordinates ι J)) (localizationIso ι h i hi).hom ≫ affineMap _
  rw [← affineMap_comp]
  congr 1
  exact MonoidWithZeroHom.ext (fun a => (localizationEquiv_of ι h i hi a).symm)

/-- Every restriction from a nonempty chart index is an open immersion. -/
theorem restriction_isOpenImmersion {I J : Finset ι} (h : I ⊆ J) (hI : I.Nonempty) :
    SheafedSpace.IsOpenImmersion (restriction ι h).toHom := by
  obtain ⟨i, hi⟩ := hI
  rw [restriction_factor ι h i hi]
  change SheafedSpace.IsOpenImmersion
    ((forget.mapIso (affineLocalizationIso ι h i hi)).hom ≫
      PointedMonoidSheaf.affineMap (PointedMonoidLocalization.of
        (Submonoid.powers (denominator ι I J i hi))))
  infer_instance

/-- The image of an overlap restriction is the computed principal open. -/
theorem restriction_range {I J : Finset ι} (h : I ⊆ J) (i : ι) (hi : i ∈ I) :
    Set.range (restriction ι h).toHom.hom.base = basicOpen (denominator ι I J i hi) := by
  rw [restriction_factor ι h i hi]
  change Set.range ((PointedMonoidSheaf.affineMap
      (PointedMonoidLocalization.of (Submonoid.powers (denominator ι I J i hi)))).hom.base ∘
      (affineLocalizationIso ι h i hi).hom.toHom.hom.base) = _
  have hs := (TopCat.homeoOfIso
    ((SheafedSpace.forget _).mapIso (forget.mapIso (affineLocalizationIso ι h i hi)))).surjective
  change Function.Surjective (affineLocalizationIso ι h i hi).hom.toHom.hom.base at hs
  rw [hs.range_comp]
  exact PointedMonoidScheme.principal_range _

/-- Overlap ranges compute actual intersections inside any common chart. -/
theorem restriction_range_intersection {K I J : Finset ι} (hI : K ⊆ I) (hJ : K ⊆ J)
    (k : ι) (hk : k ∈ K) :
    Set.range (restriction ι (Finset.subset_union_left : I ⊆ I ∪ J)).toHom.hom.base =
      (restriction ι hI).toHom.hom.base ⁻¹'
        Set.range (restriction ι hJ).toHom.hom.base := by
  rw [restriction_range ι Finset.subset_union_left k (hI hk),
    restriction_range ι hJ k hk]
  ext p
  change denominator ι I (I ∪ J) k (hI hk) ∉ p ↔
    denominator ι K J k hk ∉ PointedMonoidSpectrum.comap (inclusion ι hI) p
  rw [denominator_not_mem_iff, denominator_not_mem_iff]
  simp only [PointedMonoidSpectrum.mem_comap, inclusion_ratioCoordinate]
  constructor
  · intro hs j hj
    exact hs j (Finset.mem_union_right I hj)
  · intro hs j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact PointedMonoidSpectrum.not_mem_of_isUnit p
        (ratioCoordinate_isUnit ι I k j (hI hk) hj)
    · exact hs j hj

/-- Open immersions with the computed intersection image form a pullback.
The lift is the native sheafed-space open-immersion lift. -/
def openIntersectionIsLimit {W X Y Z : PointedMonoidScheme.Space.{u}}
    (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [SheafedSpace.IsOpenImmersion a] [SheafedSpace.IsOpenImmersion g]
    (hab : a ≫ f = b ≫ g)
    (hr : Set.range a.hom.base = f.hom.base ⁻¹' Set.range g.hom.base) :
    IsLimit (PullbackCone.mk a b hab) := by
  apply PullbackCone.isLimitAux'
  intro s
  have hs : Set.range s.fst.hom.base ⊆ Set.range a.hom.base := by
    rintro _ ⟨x, rfl⟩
    rw [hr]
    refine ⟨s.snd.hom.base x, ?_⟩
    exact (congrArg (fun q : s.pt ⟶ Z => q.hom.base x) s.condition).symm
  let l := PointedMonoidScheme.liftOpen a s.fst hs
  have hl : l ≫ a = s.fst := PointedMonoidScheme.liftOpen_fac _ _ _
  have hb : l ≫ b = s.snd := by
    apply (cancel_mono g).mp
    rw [Category.assoc, ← hab, ← Category.assoc, hl]
    exact s.condition
  refine ⟨l, hl, hb, ?_⟩
  intro m hm _
  exact (cancel_mono a).mp (hm.trans hl.symm)

/-- The union-index affine is the actual intersection of two overlap charts. -/
def intersectionIsLimit {K I J : Finset ι} (hI : K ⊆ I) (hJ : K ⊆ J)
    (k : ι) (hk : k ∈ K) :
    IsLimit (PullbackCone.mk
      (restriction ι (Finset.subset_union_left : I ⊆ I ∪ J)).toHom
      (restriction ι (Finset.subset_union_right : J ⊆ I ∪ J)).toHom
      (show (restriction ι (Finset.subset_union_left : I ⊆ I ∪ J)).toHom ≫
          (restriction ι hI).toHom =
        (restriction ι (Finset.subset_union_right : J ⊆ I ∪ J)).toHom ≫
          (restriction ι hJ).toHom from by
        change (restriction ι Finset.subset_union_left ≫ restriction ι hI).toHom =
          (restriction ι Finset.subset_union_right ≫ restriction ι hJ).toHom
        simp only [restriction_comp])) := by
  letI := restriction_isOpenImmersion ι
    (Finset.subset_union_left : I ⊆ I ∪ J) ⟨k, hI hk⟩
  letI := restriction_isOpenImmersion ι hJ ⟨k, hk⟩
  apply openIntersectionIsLimit
  exact restriction_range_intersection ι hI hJ k hk

namespace Gluing

abbrev overlap (a b : ι) := (intersection ι {a, b}).toSheafedSpace
abbrev chartSpace (a : ι) := (intersection ι {a}).toSheafedSpace

def arrow (a b : ι) : overlap ι a b ⟶ chartSpace ι a :=
  (restriction ι (by simp : ({a} : Finset ι) ⊆ {a, b})).toHom

instance arrow_open (a b : ι) : SheafedSpace.IsOpenImmersion (arrow ι a b) :=
  restriction_isOpenImmersion ι _ (Finset.singleton_nonempty a)

instance arrow_pullback (a b c : ι) : HasPullback (arrow ι a b) (arrow ι a c) := by
  infer_instance

def transition (a b : ι) : overlap ι a b ⟶ overlap ι b a :=
  (restriction ι (by simp [Finset.pair_comm] : ({b, a} : Finset ι) ⊆ {a, b})).toHom

/-- Native pullbacks agree with the affine three-coordinate intersection. -/
def tripleIso (a b c : ι) :
    (intersection ι ({a, b} ∪ {a, c})).toSheafedSpace ≅
      pullback (arrow ι a b) (arrow ι a c) :=
  (intersectionIsLimit ι (by simp : ({a} : Finset ι) ⊆ {a, b})
    (by simp : ({a} : Finset ι) ⊆ {a, c}) a (by simp)).conePointUniqueUpToIso
      (pullback.isLimit _ _)

@[reassoc (attr := simp)] theorem tripleIso_hom_fst (a b c : ι) :
    (tripleIso ι a b c).hom ≫ pullback.fst _ _ =
      (restriction ι (Finset.subset_union_left : ({a, b} : Finset ι) ⊆ {a, b} ∪ {a, c})).toHom :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left

@[reassoc (attr := simp)] theorem tripleIso_hom_snd (a b c : ι) :
    (tripleIso ι a b c).hom ≫ pullback.snd _ _ =
      (restriction ι (Finset.subset_union_right : ({a, c} : Finset ι) ⊆ {a, b} ∪ {a, c})).toHom :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right

/-- Rotation of a triple intersection through its coordinate-independent affine model. -/
def triple (a b c : ι) : pullback (arrow ι a b) (arrow ι a c) ⟶
    pullback (arrow ι b c) (arrow ι b a) :=
  (tripleIso ι a b c).inv ≫
    (restriction ι (by simp [Finset.subset_iff] :
      ({b, c} ∪ {b, a} : Finset ι) ⊆ {a, b} ∪ {a, c})).toHom ≫
    (tripleIso ι b c a).hom

/-- Native gluing data for an arbitrary finite set of homogeneous coordinates. -/
def data : SheafedSpace.GlueData PointedCommMonCat.{u} where
  J := ι
  U := chartSpace ι
  V ab := overlap ι ab.1 ab.2
  f := arrow ι
  f_id a := by
    refine ⟨⟨(restriction ι (by simp : ({a, a} : Finset ι) ⊆ {a})).toHom, ?_, ?_⟩⟩
    · change (restriction ι _).toHom ≫ (restriction ι _).toHom = _
      rw [restriction_toHom_comp]
      change (restriction ι (Finset.Subset.refl {a, a})).toHom = _
      rw [restriction_refl]
      rfl
    · change (restriction ι _).toHom ≫ (restriction ι _).toHom = _
      rw [restriction_toHom_comp]
      change (restriction ι (Finset.Subset.refl {a})).toHom = _
      rw [restriction_refl]
      rfl
  t := transition ι
  t_id a := by
    change (restriction ι (Finset.Subset.refl {a, a})).toHom = 𝟙 _
    rw [restriction_refl]
    rfl
  t' := triple ι
  t_fac a b c := by
    apply (cancel_epi (tripleIso ι a b c).hom).mp
    simp only [triple, Category.assoc, Iso.hom_inv_id_assoc, tripleIso_hom_snd]
    rw [← Category.assoc, tripleIso_hom_fst]
    simp only [transition, restriction_toHom_comp]
  cocycle a b c := by
    apply (cancel_epi (tripleIso ι a b c).hom).mp
    simp only [triple, Category.assoc, Iso.hom_inv_id_assoc]
    simp only [restriction_toHom_comp_assoc]
    change (restriction ι (Finset.Subset.refl _)).toHom ≫
      (tripleIso ι a b c).hom = _
    rw [restriction_refl]
    exact Category.id_comp _
  f_open := by infer_instance

end Gluing

/-- Projective space built from its actual homogeneous-coordinate intersections. -/
def projective (ι : Type u) [Fintype ι] [DecidableEq ι] : PointedMonoidScheme.Scheme.{u} :=
  glue (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine)

/-- Every finite dimension is part of the same construction. -/
abbrev projectiveSpace (n : ℕ) := projective (Fin (n + 1))

/-- The actual homogeneous-coordinate charts of the intrinsic projective scheme. -/
def chart (i : ι) : intersection ι {i} ⟶ projective ι :=
  glueι (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i

instance chart_open (i : ι) : SheafedSpace.IsOpenImmersion (chart ι i).toHom :=
  (Gluing.data ι).ιIsOpenImmersion i

/-- Every point lies in an actual affine chart, uniformly in the dimension. -/
theorem charts_surjective (p : projective ι) : ∃ i x, (chart ι i).toHom.hom.base x = p :=
  glueι_jointly_surjective (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) p

/-- Each maximal chart is the already constructed finite affine space. -/
def affineChartIso (i : ι) :
    PointedMonoidAffineSpace.space {j : ι // j ≠ i} ≅ intersection ι {i} :=
  spec.mapIso (affineCoordinateIso ι i).op

/-- The native glued overlap has exactly the supplied first restriction map. -/
theorem glueOverlapLeft_eq (i j : ι) :
    glueOverlapLeft (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j =
      restriction ι (by simp : ({i} : Finset ι) ⊆ {i, j}) := rfl

/-- The native glued overlap has exactly the supplied second restriction map. -/
theorem glueOverlapRight_eq (i j : ι) :
    glueOverlapRight (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j =
      restriction ι (by simp : ({j} : Finset ι) ⊆ {i, j}) := by
  apply PointedMonoidScheme.Scheme.Hom.ext
  change (restriction ι (by simp [Finset.pair_comm] : ({j, i} : Finset ι) ⊆ {i, j})).toHom ≫
    (restriction ι (by simp : ({j} : Finset ι) ⊆ {j, i})).toHom = _
  rw [restriction_toHom_comp]

/-- The two actual overlap inclusions agree in the intrinsic projective scheme. -/
theorem overlap_condition (i j : ι) :
    restriction ι (by simp : ({i} : Finset ι) ⊆ {i, j}) ≫ chart ι i =
      restriction ι (by simp : ({j} : Finset ι) ⊆ {i, j}) ≫ chart ι j := by
  have h := (gluePullbackCone (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j).condition
  change glueOverlapLeft (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j ≫ chart ι i =
    glueOverlapRight (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j ≫ chart ι j at h
  simpa only [glueOverlapLeft_eq, glueOverlapRight_eq] using h

/-- With one homogeneous coordinate the single affine chart is the entire scheme. -/
def singletonChartIso [Subsingleton ι] (i : ι) : intersection ι {i} ≅ projective ι := by
  have hr : Set.range (𝟙 (projective ι).toSheafedSpace : (projective ι).toSheafedSpace ⟶ (projective ι).toSheafedSpace).hom.base ⊆
      Set.range (chart ι i).toHom.hom.base := by
    intro p _
    obtain ⟨j, x, hx⟩ := charts_surjective ι p
    cases Subsingleton.elim j i
    exact ⟨x, hx⟩
  apply isoOfSheafedSpaceIso
  refine ⟨(chart ι i).toHom,
    PointedMonoidScheme.liftOpen (chart ι i).toHom (𝟙 _) hr, ?_, ?_⟩
  · apply (cancel_mono (chart ι i).toHom).mp
    simp only [Category.assoc, PointedMonoidScheme.liftOpen_fac, Category.comp_id,
      Category.id_comp]
  · exact PointedMonoidScheme.liftOpen_fac _ _ _

/-- The zero-dimensional projective scheme is terminal among all intrinsic schemes. -/
def zeroDimensionalIsTerminal [Subsingleton ι] (i : ι) : IsTerminal (projective ι) := by
  letI : IsEmpty {j : ι // j ≠ i} := ⟨fun j => j.property (Subsingleton.elim _ _)⟩
  exact (PointedMonoidAffineSpace.zeroIsTerminal {j : ι // j ≠ i}).ofIso
    (affineChartIso ι i ≪≫ singletonChartIso ι i)

/-- In particular P⁰ is the terminal pointed-monoid scheme. -/
def zeroDimensionalIso : projectiveSpace 0 ≅ baseScheme :=
  (zeroDimensionalIsTerminal (Fin 1) 0).uniqueUpToIso baseSchemeIsTerminal

/-- Compatible local scheme maps descend from the actual finite projective atlas. -/
def desc {X : PointedMonoidScheme.Scheme.{u}} (f : ∀ i, intersection ι {i} ⟶ X)
    (h : ∀ i j, restriction ι (by simp : ({i} : Finset ι) ⊆ {i, j}) ≫ f i =
      restriction ι (by simp : ({j} : Finset ι) ⊆ {i, j}) ≫ f j) : projective ι ⟶ X :=
  glueDesc (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) f (by
    intro i j
    have hh : glueOverlapLeft (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j ≫ f i =
        glueOverlapRight (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j ≫ f j := by
      simpa only [glueOverlapLeft_eq, glueOverlapRight_eq] using h i j
    have hh' := congrArg Hom.toHom hh
    change (Gluing.data ι).f i j ≫ (f i).toHom =
      ((Gluing.data ι).t i j ≫ (Gluing.data ι).f j i) ≫ (f j).toHom at hh'
    simpa only [Category.assoc] using hh')

@[simp] theorem chart_desc {X : PointedMonoidScheme.Scheme.{u}}
    (f : ∀ i, intersection ι {i} ⟶ X) (h) (i : ι) :
    chart ι i ≫ desc ι f h = f i := glueι_desc _ _ _ _ _

/-- The actual chart equations determine every map from finite projective space. -/
theorem hom_ext {X : PointedMonoidScheme.Scheme.{u}} {f g : projective ι ⟶ X}
    (h : ∀ i, chart ι i ≫ f = chart ι i ≫ g) : f = g :=
  glue_hom_ext (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) f g h

/-- The named free affine line is identified with either P¹ lattice chart. -/
def lineChartIso (i : Fin 2) : PointedMonoidProjectiveLine.affineLine ≅ intersection (Fin 2) {i} :=
  spec.mapIso (lineCoordinateIso i).op

/-- The named Laurent torus is identified with the actual P¹ double overlap. -/
def lineOverlapIso : PointedMonoidProjectiveLine.torus ≅ intersection (Fin 2) {0, 1} :=
  spec.mapIso lineOverlapCoordinatesIso.op

/-- The actual first restriction is the named positive Laurent inclusion. -/
@[reassoc] theorem line_overlap_left : lineOverlapIso.hom ≫
    restriction (Fin 2) (by simp : ({0} : Finset (Fin 2)) ⊆ {0, 1}) ≫ (lineChartIso 0).inv =
      PointedMonoidProjectiveLine.overlap₀ := by
  change affineMap lineOverlapCoordinatesIso.hom ≫ affineMap (inclusion (Fin 2) (by simp)) ≫
    affineMap (lineCoordinateIso 0).inv = _
  rw [← affineMap_comp, ← affineMap_comp]
  exact congrArg affineMap lineOverlap_left

/-- The actual second restriction uses inversion of the named Laurent coordinate. -/
@[reassoc] theorem line_overlap_right : lineOverlapIso.hom ≫
    restriction (Fin 2) (by simp : ({1} : Finset (Fin 2)) ⊆ {0, 1}) ≫ (lineChartIso 1).inv =
      PointedMonoidProjectiveLine.overlapInf := by
  change affineMap lineOverlapCoordinatesIso.hom ≫ affineMap (inclusion (Fin 2) (by simp)) ≫
    affineMap (lineCoordinateIso 1).inv = _
  rw [← affineMap_comp, ← affineMap_comp]
  have h := congrArg affineMap lineOverlap_right
  have hc := affineMap_comp (A := .of Free) (B := .of Laurent) (C := .of Laurent)
    PointedMonoidProjectiveLine.coordinateInclusion PointedMonoidProjectiveLine.inversionMap
  exact h.trans hc

/-- The named zero and infinity charts as maps from the lattice presentation. -/
def lineChartMap (i : Fin 2) : intersection (Fin 2) {i} ⟶ PointedMonoidProjectiveLine.projectiveLine :=
  (lineChartIso i).inv ≫ PointedMonoidProjectiveLine.chart (decide (i = 1))

/-- The positive and inverse Laurent restrictions give the named P¹ overlap equation. -/
theorem lineChartMap_overlap :
    restriction (Fin 2) (by simp : ({0} : Finset (Fin 2)) ⊆ {0, 1}) ≫ lineChartMap 0 =
      restriction (Fin 2) (by simp : ({1} : Finset (Fin 2)) ⊆ {0, 1}) ≫ lineChartMap 1 := by
  apply (cancel_epi lineOverlapIso.hom).mp
  change lineOverlapIso.hom ≫ _ ≫ (lineChartIso 0).inv ≫ PointedMonoidProjectiveLine.chart false =
    lineOverlapIso.hom ≫ _ ≫ (lineChartIso 1).inv ≫ PointedMonoidProjectiveLine.chart true
  rw [line_overlap_left_assoc, line_overlap_right_assoc]
  exact PointedMonoidProjectiveLine.overlap_condition

/-- Compatibility includes the self overlaps as well as the two distinct charts. -/
theorem lineChartMap_compatible (i j : Fin 2) :
    restriction (Fin 2) (by simp : ({i} : Finset (Fin 2)) ⊆ {i, j}) ≫ lineChartMap i =
      restriction (Fin 2) (by simp : ({j} : Finset (Fin 2)) ⊆ {i, j}) ≫ lineChartMap j := by
  have hswap (J K : Finset (Fin 2)) (e : J = K) (a : Fin 2)
      (hJ : {a} ⊆ J) (hK : {a} ⊆ K) :
      HEq (restriction (Fin 2) (I := {a}) (J := J) hJ ≫ lineChartMap a)
        (restriction (Fin 2) (I := {a}) (J := K) hK ≫ lineChartMap a) := by
    subst K
    rfl
  fin_cases i <;> fin_cases j
  · rfl
  · exact lineChartMap_overlap
  · change restriction (Fin 2) (by simp : ({1} : Finset (Fin 2)) ⊆ {1, 0}) ≫ lineChartMap 1 =
      restriction (Fin 2) (by simp : ({0} : Finset (Fin 2)) ⊆ {1, 0}) ≫ lineChartMap 0
    convert lineChartMap_overlap.symm using 1
    · simp [Finset.pair_comm]
    · exact hswap _ _ (Finset.pair_comm _ _) _ _ _
    · exact hswap _ _ (Finset.pair_comm _ _) _ _ _
  · rfl

/-- Descent constructs the map to the independently published named projective line. -/
def lineComparison : projectiveSpace 1 ⟶ PointedMonoidProjectiveLine.projectiveLine :=
  desc (Fin 2) lineChartMap lineChartMap_compatible

@[simp] theorem chart_lineComparison (i : Fin 2) :
    chart (Fin 2) i ≫ lineComparison = lineChartMap i := chart_desc _ _ _ _

/-- The named Laurent overlap also glues the inverse charts into intrinsic P¹. -/
theorem line_inverse_overlap :
    PointedMonoidProjectiveLine.overlap₀ ≫ (lineChartIso 0).hom ≫ chart (Fin 2) 0 =
      PointedMonoidProjectiveLine.overlapInf ≫ (lineChartIso 1).hom ≫ chart (Fin 2) 1 := by
  rw [← line_overlap_left, ← line_overlap_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [overlap_condition]

/-- The named line's actual pushout property gives the inverse map. -/
def lineInverse : PointedMonoidProjectiveLine.projectiveLine ⟶ projectiveSpace 1 :=
  PointedMonoidProjectiveLine.desc ((lineChartIso 0).hom ≫ chart (Fin 2) 0)
    ((lineChartIso 1).hom ≫ chart (Fin 2) 1) line_inverse_overlap

@[simp] theorem namedChart_lineInverse (i : Fin 2) :
    PointedMonoidProjectiveLine.chart (decide (i = 1)) ≫ lineInverse =
      (lineChartIso i).hom ≫ chart (Fin 2) i := by
  fin_cases i
  · exact PointedMonoidProjectiveLine.chart_false_desc _ _ _
  · exact PointedMonoidProjectiveLine.chart_true_desc _ _ _

/-- P¹ in the all-dimensional construction is the named inversion-glued line. -/
def lineComparisonIso : projectiveSpace 1 ≅ PointedMonoidProjectiveLine.projectiveLine where
  hom := lineComparison
  inv := lineInverse
  hom_inv_id := by
    apply hom_ext (Fin 2)
    intro i
    rw [← Category.assoc, chart_lineComparison]
    simp only [lineChartMap, Category.assoc, namedChart_lineInverse,
      Iso.inv_hom_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply PointedMonoidProjectiveLine.hom_ext
    · change PointedMonoidProjectiveLine.chart (decide ((0 : Fin 2) = 1)) ≫
        lineInverse ≫ lineComparison = _
      rw [← Category.assoc, namedChart_lineInverse, Category.assoc, chart_lineComparison]
      simp [lineChartMap, Iso.hom_inv_id_assoc]
    · change PointedMonoidProjectiveLine.chart (decide ((1 : Fin 2) = 1)) ≫
        lineInverse ≫ lineComparison = _
      rw [← Category.assoc, namedChart_lineInverse, Category.assoc, chart_lineComparison]
      simp [lineChartMap, Iso.hom_inv_id_assoc]

/-- Coordinate relabeling on the actual maximal chart schemes. -/
def chartPermutation (σ : Equiv.Perm ι) (i : ι) : intersection ι {i} ⟶ intersection ι {σ i} :=
  affineMap (chartReindex ι σ i)

/-- Coordinate relabeling on the actual double-chart scheme. -/
def overlapPermutation (σ : Equiv.Perm ι) (i j : ι) :
    intersection ι {i, j} ⟶ intersection ι {σ i, σ j} := affineMap (overlapReindex ι σ i j)

@[reassoc] theorem permutation_restriction_left (σ : Equiv.Perm ι) (i j : ι) :
    restriction ι (by simp : ({i} : Finset ι) ⊆ {i, j}) ≫ chartPermutation ι σ i =
      overlapPermutation ι σ i j ≫ restriction ι (by simp : ({σ i} : Finset ι) ⊆ {σ i, σ j}) := by
  change affineMap _ ≫ affineMap _ = affineMap _ ≫ affineMap _
  rw [← affineMap_comp, ← affineMap_comp]
  exact congrArg affineMap (reindex_inclusion_left ι σ i j)

@[reassoc] theorem permutation_restriction_right (σ : Equiv.Perm ι) (i j : ι) :
    restriction ι (by simp : ({j} : Finset ι) ⊆ {i, j}) ≫ chartPermutation ι σ j =
      overlapPermutation ι σ i j ≫ restriction ι (by simp : ({σ j} : Finset ι) ⊆ {σ i, σ j}) := by
  change affineMap _ ≫ affineMap _ = affineMap _ ≫ affineMap _
  rw [← affineMap_comp, ← affineMap_comp]
  exact congrArg affineMap (reindex_inclusion_right ι σ i j)

/-- Actual overlap compatibility for the projective permutation map. -/
theorem permutation_compatible (σ : Equiv.Perm ι) (i j : ι) :
    restriction ι (by simp : ({i} : Finset ι) ⊆ {i, j}) ≫
        chartPermutation ι σ i ≫ chart ι (σ i) =
      restriction ι (by simp : ({j} : Finset ι) ⊆ {i, j}) ≫
        chartPermutation ι σ j ≫ chart ι (σ j) := by
  rw [permutation_restriction_left_assoc, permutation_restriction_right_assoc, overlap_condition]

/-- Permutations act on the genuinely glued projective scheme in every dimension. -/
def permutation (σ : Equiv.Perm ι) : projective ι ⟶ projective ι :=
  desc ι (fun i => chartPermutation ι σ i ≫ chart ι (σ i)) (permutation_compatible ι σ)

@[simp, reassoc] theorem chart_permutation (σ : Equiv.Perm ι) (i : ι) :
    chart ι i ≫ permutation ι σ = chartPermutation ι σ i ≫ chart ι (σ i) := chart_desc _ _ _ _

@[simp] theorem permutation_refl : permutation ι (Equiv.refl ι) = 𝟙 _ := by
  apply hom_ext ι
  intro i
  rw [chart_permutation]
  have hid := spec.map_id (Opposite.op (.of (Coordinates ι {i})))
  change affineMap (MonoidWithZeroHom.id (Coordinates ι {i})) = 𝟙 (intersection ι {i}) at hid
  have hc := congrArg (fun f : Coordinates ι {i} →*₀ Coordinates ι {i} =>
    affineMap (A := .of (Coordinates ι {i})) (B := .of (Coordinates ι {i})) f)
    (chartReindex_refl ι i)
  have hh : chartPermutation ι (Equiv.refl ι) i = 𝟙 (intersection ι {i}) := hc.trans hid
  exact (congrArg (fun f => f ≫ chart ι i) hh).trans (by simp)

/-- Composition follows from the coordinate pullbacks and chart descent. -/
theorem permutation_trans (σ τ : Equiv.Perm ι) :
    permutation ι (σ.trans τ) = permutation ι σ ≫ permutation ι τ := by
  apply hom_ext ι
  intro i
  rw [chart_permutation, chart_permutation_assoc, chart_permutation]
  have h := congrArg
    (fun f : Coordinates ι {τ (σ i)} →*₀ Coordinates ι {i} =>
      affineMap (A := .of (Coordinates ι {τ (σ i)})) (B := .of (Coordinates ι {i})) f)
    (chartReindex_trans ι σ τ i)
  have hc := affineMap_comp (A := .of (Coordinates ι {τ (σ i)}))
    (B := .of (Coordinates ι {σ i})) (C := .of (Coordinates ι {i}))
    (chartReindex ι τ (σ i)) (chartReindex ι σ i)
  have hh : chartPermutation ι (σ.trans τ) i =
      chartPermutation ι σ i ≫ chartPermutation ι τ (σ i) := h.trans hc
  rw [hh, Category.assoc]
  rfl

/-- Every coordinate permutation is an actual intrinsic scheme automorphism. -/
def permutationIso (σ : Equiv.Perm ι) : projective ι ≅ projective ι where
  hom := permutation ι σ
  inv := permutation ι σ.symm
  hom_inv_id := by rw [← permutation_trans, Equiv.self_trans_symm, permutation_refl]
  inv_hom_id := by rw [← permutation_trans, Equiv.symm_trans_self, permutation_refl]

namespace TorusAction

/-- The effective projective torus has one character for each nonpivot coordinate. -/
abbrev torus (p : ι) := PointedMonoidTorus.space {j : ι // j ≠ p}

private theorem pair_natural {A B : PointedCommMonCat.{u}} {X Y : PointedMonoidScheme.Scheme.{u}}
    (q : Y ⟶ X) (a : X ⟶ affine A) (b : X ⟶ affine B) :
    q ≫ pairToAffine a b = pairToAffine (q ≫ a) (q ≫ b) := by
  apply affineProduct_hom_ext <;> simp only [Category.assoc, pairToAffine_fst, pairToAffine_snd]

private theorem affineProductMap_fst {A B A' B' : PointedCommMonCat.{u}}
    (f : A' ⟶ A) (g : B' ⟶ B) :
    affineMap (coprod.map f g) ≫ affineProductFst A' B' = affineProductFst A B ≫ affineMap f := by
  change affineMap _ ≫ affineMap _ = affineMap _ ≫ affineMap _
  rw [← affineMap_comp, ← affineMap_comp]
  exact congrArg affineMap (coprod.inl_map f g)

private theorem affineProductMap_snd {A B A' B' : PointedCommMonCat.{u}}
    (f : A' ⟶ A) (g : B' ⟶ B) :
    affineMap (coprod.map f g) ≫ affineProductSnd A' B' = affineProductSnd A B ≫ affineMap g := by
  change affineMap _ ≫ affineMap _ = affineMap _ ≫ affineMap _
  rw [← affineMap_comp, ← affineMap_comp]
  exact congrArg affineMap (coprod.inr_map f g)

private theorem pair_map {A B A' B' : PointedCommMonCat.{u}}
    (f : A' ⟶ A) (g : B' ⟶ B) {X : PointedMonoidScheme.Scheme.{u}}
    (a : X ⟶ affine A) (b : X ⟶ affine B) :
    pairToAffine a b ≫ affineMap (coprod.map f g) =
      pairToAffine (a ≫ affineMap f) (b ≫ affineMap g) := by
  apply affineProduct_hom_ext
  · rw [Category.assoc, affineProductMap_fst, ← Category.assoc, pairToAffine_fst, pairToAffine_fst]
  · rw [Category.assoc, affineProductMap_snd, ← Category.assoc, pairToAffine_snd, pairToAffine_snd]

/-- Torus scaling on a chart intersection, for an arbitrary intrinsic test scheme. -/
def localScale (p : ι) (I : Finset ι) {X : PointedMonoidScheme.Scheme.{u}}
    (t : X ⟶ torus ι p) (a : X ⟶ intersection ι I) : X ⟶ intersection ι I :=
  pairToAffine t a ≫ affineMap (torusCoaction ι p I)

/-- Local scaling is natural under all local scheme maps of the source. -/
theorem localScale_natural (p : ι) (I : Finset ι) {X Y : PointedMonoidScheme.Scheme.{u}}
    (q : Y ⟶ X) (t : X ⟶ torus ι p) (a : X ⟶ intersection ι I) :
    q ≫ localScale ι p I t a = localScale ι p I (q ≫ t) (q ≫ a) := by
  unfold localScale
  rw [← Category.assoc, pair_natural]

/-- The algebraic coaction induces compatibility with every actual restriction map. -/
theorem localScale_restriction (p : ι) {I J : Finset ι} (h : I ⊆ J)
    {X : PointedMonoidScheme.Scheme.{u}} (t : X ⟶ torus ι p) (a : X ⟶ intersection ι J) :
    localScale ι p J t a ≫ restriction ι h = localScale ι p I t (a ≫ restriction ι h) := by
  have hc := congrArg
    (fun f : Coordinates ι I →*₀
      (PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) ⨿
        PointedCommMonCat.of (Coordinates ι J) : PointedCommMonCat) =>
      affineMap (A := .of (Coordinates ι I)) f) (torusCoaction_inclusion ι p h)
  have hleft := affineMap_comp (A := .of (Coordinates ι I)) (B := .of (Coordinates ι J))
    (C := .of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) ⨿ .of (Coordinates ι J))
    (inclusion ι h) (torusCoaction ι p J)
  have hright := affineMap_comp (A := .of (Coordinates ι I))
    (B := .of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) ⨿ .of (Coordinates ι I))
    (C := .of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) ⨿ .of (Coordinates ι J))
    (torusCoaction ι p I) (coprod.map (𝟙 _) (inclusion ι h))
  have he := hleft.symm.trans (hc.trans hright)
  unfold localScale restriction
  rw [Category.assoc, he, ← Category.assoc, pair_map]
  have hid := spec.map_id (Opposite.op (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})))
  change affineMap (𝟙 (PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}))) = 𝟙 _ at hid
  rw [hid, Category.comp_id]

/-- Scaling compatible chart maps gives compatible maps into the glued scheme. -/
theorem localScale_compatible (p : ι) {X : PointedMonoidScheme.Scheme.{u}}
    (t : X ⟶ torus ι p) (i j : ι) (a : X ⟶ intersection ι {i}) (b : X ⟶ intersection ι {j})
    (h : a ≫ chart ι i = b ≫ chart ι j) :
    localScale ι p {i} t a ≫ chart ι i = localScale ι p {j} t b ≫ chart ι j := by
  let s := PullbackCone.mk a b h
  let q : X ⟶ intersection ι {i, j} :=
    (gluePullbackIsLimit (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j).lift s
  have hi := (gluePullbackIsLimit (Gluing.data ι)
    (fun a => (intersection ι {a}).locallyAffine) i j).fac s WalkingCospan.left
  have hj := (gluePullbackIsLimit (Gluing.data ι)
    (fun a => (intersection ι {a}).locallyAffine) i j).fac s WalkingCospan.right
  change q ≫ glueOverlapLeft (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j = a at hi
  change q ≫ glueOverlapRight (Gluing.data ι) (fun a => (intersection ι {a}).locallyAffine) i j = b at hj
  rw [glueOverlapLeft_eq] at hi
  rw [glueOverlapRight_eq] at hj
  rw [← hi, ← hj, ← localScale_restriction, ← localScale_restriction,
    Category.assoc, Category.assoc, overlap_condition]

section Source
variable {X : PointedMonoidScheme.Scheme.{u}} (f : X ⟶ projective ι)

/-- The actual inverse-image chart cover of an arbitrary intrinsic morphism. -/
def sourceOpen (i : ι) : Opens X := (Opens.map f.toHom.hom.base).obj (openRange (chart ι i))

theorem source_cover (x : X) :
    ∃ i y, (X.ofRestrict (sourceOpen ι f i)).toHom.hom.base y = x := by
  obtain ⟨i, a, ha⟩ := charts_surjective ι (f.toHom.hom.base x)
  exact ⟨i, ⟨x, a, ha⟩, rfl⟩

/-- The original projective map factors through each chart on its source open. -/
def sourceLift (i : ι) : X.restrict (sourceOpen ι f i) ⟶ intersection ι {i} :=
  factorOpen (chart ι i) (X.ofRestrict (sourceOpen ι f i) ≫ f) (by
    rintro _ ⟨x, rfl⟩
    exact x.property)

@[simp, reassoc] theorem sourceLift_fac (i : ι) :
    sourceLift ι f i ≫ chart ι i = X.ofRestrict (sourceOpen ι f i) ≫ f := factorOpen_fac _ _ _

/-- The local action on the actual inverse-image chart cover. -/
def sourceScale (p : ι) (t : X ⟶ torus ι p) (i : ι) :
    X.restrict (sourceOpen ι f i) ⟶ projective ι :=
  localScale ι p {i} (X.ofRestrict (sourceOpen ι f i) ≫ t) (sourceLift ι f i) ≫ chart ι i

/-- The local action maps agree on the actual source-cover pullbacks. -/
theorem sourceScale_compatible (p : ι) (t : X ⟶ torus ι p) (i j : ι) :
    pullback.fst (X.ofRestrict (sourceOpen ι f i)).toHom (X.ofRestrict (sourceOpen ι f j)).toHom ≫
        (sourceScale ι f p t i).toHom =
      pullback.snd (X.ofRestrict (sourceOpen ι f i)).toHom (X.ofRestrict (sourceOpen ι f j)).toHom ≫
        (sourceScale ι f p t j).toHom := by
  let W : PointedMonoidScheme.Scheme.{u} :=
    ⟨pullback (X.ofRestrict (sourceOpen ι f i)).toHom (X.ofRestrict (sourceOpen ι f j)).toHom,
      PointedMonoidScheme.LocallyAffine.of_openImmersion (pullback.fst _ _)
        (X.restrict (sourceOpen ι f i)).locallyAffine⟩
  let a : W ⟶ X.restrict (sourceOpen ι f i) :=
    ⟨pullback.fst _ _, PointedMonoidScheme.isLocal_of_openImmersion _⟩
  let b : W ⟶ X.restrict (sourceOpen ι f j) :=
    ⟨pullback.snd _ _, PointedMonoidScheme.isLocal_of_openImmersion _⟩
  have he : a ≫ X.ofRestrict (sourceOpen ι f i) = b ≫ X.ofRestrict (sourceOpen ι f j) :=
    Hom.ext pullback.condition
  have hlocal : (a ≫ sourceLift ι f i) ≫ chart ι i = (b ≫ sourceLift ι f j) ≫ chart ι j := by
    rw [Category.assoc, sourceLift_fac, ← Category.assoc, he]
    simp only [Category.assoc, sourceLift_fac]
  have hh : a ≫ sourceScale ι f p t i = b ≫ sourceScale ι f p t j := by
    simp only [sourceScale, ← Category.assoc, localScale_natural]
    rw [he]
    exact localScale_compatible ι p _ i j _ _ hlocal
  exact congrArg Hom.toHom hh

/-- Actual open-cover descent constructs the action on any intrinsic test scheme. -/
def scale (p : ι) (t : X ⟶ torus ι p) : X ⟶ projective ι :=
  coverDesc (fun i => X.restrict (sourceOpen ι f i)) X (fun i => X.ofRestrict (sourceOpen ι f i))
    (source_cover ι f) (sourceScale ι f p t) (sourceScale_compatible ι f p t)

@[simp] theorem source_scale (p : ι) (t : X ⟶ torus ι p) (i : ι) :
    X.ofRestrict (sourceOpen ι f i) ≫ scale ι f p t = sourceScale ι f p t i :=
  coverDesc_chart _ _ _ _ _ _ i

/-- Refinement of inverse-image chart covers under an arbitrary source map. -/
def sourcePullback {Y : PointedMonoidScheme.Scheme.{u}} (q : Y ⟶ X) (i : ι) :
    Y.restrict (sourceOpen ι (q ≫ f) i) ⟶ X.restrict (sourceOpen ι f i) :=
  factorOpen (X.ofRestrict (sourceOpen ι f i))
    (Y.ofRestrict (sourceOpen ι (q ≫ f) i) ≫ q) (by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨q.toHom.hom.base y.val, y.property⟩, rfl⟩)

@[simp, reassoc] theorem sourcePullback_fac {Y : PointedMonoidScheme.Scheme.{u}} (q : Y ⟶ X) (i : ι) :
    sourcePullback ι f q i ≫ X.ofRestrict (sourceOpen ι f i) =
      Y.ofRestrict (sourceOpen ι (q ≫ f) i) ≫ q := factorOpen_fac _ _ _

@[simp] theorem sourcePullback_lift {Y : PointedMonoidScheme.Scheme.{u}} (q : Y ⟶ X) (i : ι) :
    sourcePullback ι f q i ≫ sourceLift ι f i = sourceLift ι (q ≫ f) i := by
  apply (cancel_mono (chart ι i)).mp
  rw [Category.assoc, sourceLift_fac, ← Category.assoc, sourcePullback_fac,
    Category.assoc, sourceLift_fac]

/-- The descended scaling operation is natural for every intrinsic source map. -/
theorem scale_natural (p : ι) (t : X ⟶ torus ι p) {Y : PointedMonoidScheme.Scheme.{u}} (q : Y ⟶ X) :
    q ≫ scale ι f p t = scale ι (q ≫ f) p (q ≫ t) := by
  apply cover_hom_ext (fun i => Y.restrict (sourceOpen ι (q ≫ f) i)) Y
    (fun i => Y.ofRestrict (sourceOpen ι (q ≫ f) i)) (source_cover ι (q ≫ f))
  intro i
  rw [← Category.assoc, ← sourcePullback_fac, Category.assoc, source_scale, source_scale]
  simp only [sourceScale, ← Category.assoc, localScale_natural, sourcePullback_lift]
  rw [sourcePullback_fac, Category.assoc]

end Source

/-- The global scaling operation preserves any actual chart factorization. -/
theorem scale_chart (p i : ι) {X : PointedMonoidScheme.Scheme.{u}}
    (t : X ⟶ torus ι p) (a : X ⟶ intersection ι {i}) :
    scale ι (a ≫ chart ι i) p t = localScale ι p {i} t a ≫ chart ι i := by
  apply cover_hom_ext (fun j => X.restrict (sourceOpen ι (a ≫ chart ι i) j)) X
    (fun j => X.ofRestrict (sourceOpen ι (a ≫ chart ι i) j)) (source_cover ι (a ≫ chart ι i))
  intro j
  rw [source_scale]
  simp only [sourceScale, ← Category.assoc, localScale_natural]
  apply localScale_compatible
  exact sourceLift_fac ι (a ≫ chart ι i) j

/-- The projective torus action is a morphism from the actual intrinsic product. -/
def action (p : ι) : torus ι p ⨯ projective ι ⟶ projective ι := scale ι prod.snd p prod.fst

/-- Pairing an arbitrary torus point and projective point computes the action morphism. -/
theorem action_apply (p : ι) {X : PointedMonoidScheme.Scheme.{u}}
    (t : X ⟶ torus ι p) (f : X ⟶ projective ι) :
    prod.lift t f ≫ action ι p = scale ι f p t := by
  unfold action
  rw [scale_natural, prod.lift_fst, prod.lift_snd]

private theorem chartMorphism_ext (i : ι) {X : PointedMonoidScheme.Scheme.{u}}
    {f g : X ⟶ intersection ι {i}}
    (h : ∀ (A : PointedCommMonCat.{u}) (q : affine A ⟶ X) (j : {j : ι // j ≠ i}),
      ((affineHomEquiv (.of (Coordinates ι {i})) A).symm (q ≫ f))
          (ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j.val) =
        ((affineHomEquiv (.of (Coordinates ι {i})) A).symm (q ≫ g))
          (ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j.val)) : f = g := by
  apply cover_hom_ext (fun a : PointedMonoidAtlasExtension.Chart X => affine a.monoid) X
    affineChart (affineChart_cover X)
  intro a
  apply (affineHomEquiv (.of (Coordinates ι {i})) a.monoid).symm.injective
  apply coordinateHom_ext ι i
  exact h a.monoid (affineChart a)

/-- Scaling evaluates a regular monomial by multiplying its torus character and its value. -/
theorem localScale_eval (p : ι) (I : Finset ι) {A : PointedCommMonCat.{u}}
    (t : affine A ⟶ torus ι p) (a : affine A ⟶ intersection ι I) (x : Coordinates ι I) :
    ((affineHomEquiv (.of (Coordinates ι I)) A).symm (localScale ι p I t a)) x =
      ((affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm t)
        (monomialCharacter ι p I x) * ((affineHomEquiv (.of (Coordinates ι I)) A).symm a) x := by
  have hp : pairToAffine t a = affinePair t a := by
    apply affineProduct_hom_ext <;> simp [affinePair_fst, affinePair_snd]
  rw [localScale, hp, affinePair, ← affineMap_comp]
  have he (h : (.of (Coordinates ι I) : PointedCommMonCat) ⟶ A) :
      (affineHomEquiv (.of (Coordinates ι I)) A).symm (affineMap h) = h :=
    (affineHomEquiv (.of (Coordinates ι I)) A).symm_apply_apply h
  rw [he]
  let f := (affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm t
  let g := (affineHomEquiv (.of (Coordinates ι I)) A).symm a
  change (coprod.desc f g) ((coprod.inl : (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) :
    PointedCommMonCat) ⟶ _) (monomialCharacter ι p I x) * (coprod.inr :
      (.of (Coordinates ι I) : PointedCommMonCat) ⟶ _) x) = _
  rw [map_mul]
  change ((coprod.inl : (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) : PointedCommMonCat) ⟶ _) ≫
      coprod.desc f g) (monomialCharacter ι p I x) *
    ((coprod.inr : (.of (Coordinates ι I) : PointedCommMonCat) ⟶ _) ≫ coprod.desc f g) x = _
  rw [coprod.inl_desc, coprod.inr_desc]

omit [Fintype ι] [DecidableEq ι] in
private theorem torus_mul_eval (p : ι) {A : PointedCommMonCat.{u}}
    (t s : affine A ⟶ torus ι p) (x : PointedMonoidTorus.Characters {j : ι // j ≠ p}) :
    ((affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm
      (prod.lift t s ≫ PointedMonoidTorus.multiplication {j : ι // j ≠ p})) x =
    ((affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm t) x *
      ((affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm s) x := by
  let f := (affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm t
  let g := (affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm s
  let fg : PointedMonoidTorus.Characters {j : ι // j ≠ p} →*₀ A :=
    { toFun := fun x => f x * g x
      map_zero' := by simp
      map_one' := by simp
      map_mul' a b := by simp only [map_mul]; ac_rfl }
  have he : (affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm
      (prod.lift t s ≫ PointedMonoidTorus.multiplication {j : ι // j ≠ p}) = fg := by
    apply PointedMonoidTorus.hom_ext
    intro j
    have h := PointedMonoidTorus.affinePoints_multiplication (prod.lift t s) j
    simp only [prod.lift_fst, prod.lift_snd] at h
    exact congrArg (fun u : Aˣ => (u : A)) h
  exact congrArg (fun h : PointedMonoidTorus.Characters {j : ι // j ≠ p} →*₀ A => h x) he

omit [Fintype ι] [DecidableEq ι] in
private theorem torus_one_eval (p : ι) {A : PointedCommMonCat.{u}}
    (x : Multiplicative ({j : ι // j ≠ p} →₀ ℤ)) :
    ((affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm
      (toBase (affine A) ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p})) (↑x) = 1 := by
  let e : PointedMonoidTorus.Characters {j : ι // j ≠ p} →*₀ A := WithZero.lift' 1
  have he : (affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm
      (toBase (affine A) ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p}) = e := by
    apply PointedMonoidTorus.hom_ext
    intro j
    exact congrArg (fun u : Aˣ => (u : A)) (PointedMonoidTorus.affinePoints_identity (toBase (affine A)) j)
  rw [he]
  rfl

/-- The identity torus point acts as identity on each actual affine chart. -/
theorem localScale_one (p i : ι) {X : PointedMonoidScheme.Scheme.{u}}
    (a : X ⟶ intersection ι {i}) :
    localScale ι p {i} (toBase X ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p}) a = a := by
  apply chartMorphism_ext ι i
  intro A q j
  rw [localScale_natural, localScale_eval]
  have ht : q ≫ (toBase X ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p}) =
      toBase (affine A) ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p} := by
    rw [← Category.assoc, baseScheme_hom_ext (q ≫ toBase X) (toBase (affine A))]
  rw [ht]
  have hc : ((affineHomEquiv (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) A).symm
      (toBase (affine A) ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p}))
        (monomialCharacter ι p {i} (ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j.val)) = 1 :=
    torus_one_eval ι p _
  rw [hc, one_mul]

/-- Torus multiplication gives the actual associativity equation on every affine chart. -/
theorem localScale_assoc (p i : ι) {X : PointedMonoidScheme.Scheme.{u}}
    (t s : X ⟶ torus ι p) (a : X ⟶ intersection ι {i}) :
    localScale ι p {i} t (localScale ι p {i} s a) =
      localScale ι p {i} (prod.lift t s ≫ PointedMonoidTorus.multiplication {j : ι // j ≠ p}) a := by
  apply chartMorphism_ext ι i
  intro A q j
  simp only [localScale_natural, ← Category.assoc, prod.comp_lift]
  rw [localScale_eval, localScale_eval, localScale_eval, torus_mul_eval]
  exact (mul_assoc _ _ _).symm

/-- The identity law descends to the actual nonaffine projective scheme. -/
theorem scale_one (p : ι) {X : PointedMonoidScheme.Scheme.{u}} (f : X ⟶ projective ι) :
    scale ι f p (toBase X ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p}) = f := by
  apply cover_hom_ext (fun i => X.restrict (sourceOpen ι f i)) X
    (fun i => X.ofRestrict (sourceOpen ι f i)) (source_cover ι f)
  intro i
  rw [source_scale]
  unfold sourceScale
  have ht : X.ofRestrict (sourceOpen ι f i) ≫
      (toBase X ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p}) =
      toBase (X.restrict (sourceOpen ι f i)) ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p} := by
    rw [← Category.assoc, baseScheme_hom_ext (X.ofRestrict (sourceOpen ι f i) ≫ toBase X) (toBase (X.restrict (sourceOpen ι f i)))]
  rw [ht, localScale_one, sourceLift_fac]

/-- Associativity descends through the actual inverse-image chart cover. -/
theorem scale_assoc (p : ι) {X : PointedMonoidScheme.Scheme.{u}}
    (t s : X ⟶ torus ι p) (f : X ⟶ projective ι) :
    scale ι (scale ι f p s) p t =
      scale ι f p (prod.lift t s ≫ PointedMonoidTorus.multiplication {j : ι // j ≠ p}) := by
  apply cover_hom_ext (fun i => X.restrict (sourceOpen ι f i)) X
    (fun i => X.ofRestrict (sourceOpen ι f i)) (source_cover ι f)
  intro i
  rw [scale_natural, source_scale, source_scale]
  unfold sourceScale
  rw [scale_chart, localScale_assoc]
  simp only [← Category.assoc, prod.comp_lift]

/-- Pullback of the action morphism agrees with the descended operation on every source. -/
theorem action_comp (p : ι) {X : PointedMonoidScheme.Scheme.{u}}
    (q : X ⟶ torus ι p ⨯ projective ι) :
    q ≫ action ι p = scale ι (q ≫ prod.snd) p (q ≫ prod.fst) :=
  scale_natural ι prod.snd p prod.fst q

/-- The effective split torus acts through the native module-object interface. -/
instance projectiveAction (p : ι) : ModObj (torus ι p) (projective ι) where
  smul := action ι p
  one_smul := by
    change MonoidalCategory.whiskerRight
      (toBase _ ≫ PointedMonoidTorus.identityPoint {j : ι // j ≠ p}) _ ≫ action ι p =
        (MonoidalCategory.leftUnitor _).hom
    rw [action_comp]
    simp only [← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.leftUnitor_hom]
    rw [← Category.assoc]
    have hb := baseScheme_hom_ext
      (CartesianMonoidalCategory.fst (MonoidalCategoryStruct.tensorUnit PointedMonoidScheme.Scheme.{u})
        (projective ι) ≫ toBase _) (toBase
          (MonoidalCategoryStruct.tensorUnit PointedMonoidScheme.Scheme.{u} ⨯ projective ι))
    rw [hb]
    exact scale_one ι p _
  mul_smul := by
    change MonoidalCategory.whiskerRight (PointedMonoidTorus.multiplication {j : ι // j ≠ p}) _ ≫
        action ι p =
      (MonoidalCategory.associator _ _ _).hom ≫ MonoidalCategory.whiskerLeft _ (action ι p) ≫ action ι p
    simp only [action_comp]
    simp only [← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd]
    simp only [action_comp]
    simp only [← cartesian_fst, ← cartesian_snd]
    rw [scale_assoc]
    simp only [cartesian_fst, cartesian_snd]
    rw [scale_natural]
    simp only [← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.associator_hom_snd_snd]
    simp only [cartesian_fst, cartesian_snd]
    congr 1
    rw [← Category.assoc]
    congr 1
    apply prod.hom_ext <;>
      simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd]
    all_goals simp only [cartesian_fst, cartesian_snd, prod.lift_fst, prod.lift_snd]
    all_goals simp only [← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.associator_hom_fst,
      CartesianMonoidalCategory.associator_hom_snd_fst]
    all_goals rfl

/-- Compatible torus and chart coordinate maps preserve the local scaling morphism. -/
theorem localScale_map (p q : ι) (I J : Finset ι)
    (f : Coordinates ι J →*₀ Coordinates ι I)
    (tm : PointedMonoidTorus.Characters {j : ι // j ≠ q} →*₀ PointedMonoidTorus.Characters {j : ι // j ≠ p})
    (h : (monomialCharacter ι p I).comp f = tm.comp (monomialCharacter ι q J))
    {X : PointedMonoidScheme.Scheme.{u}} (t : X ⟶ torus ι p) (a : X ⟶ intersection ι I) :
    localScale ι p I t a ≫ affineMap (A := .of (Coordinates ι J)) (B := .of (Coordinates ι I)) f =
      localScale ι q J (t ≫ affineMap
        (A := .of (PointedMonoidTorus.Characters {j : ι // j ≠ q}))
        (B := .of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) tm)
        (a ≫ affineMap (A := .of (Coordinates ι J)) (B := .of (Coordinates ι I)) f) := by
  let T := PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})
  let S := PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ q})
  let A := PointedCommMonCat.of (Coordinates ι I)
  let B := PointedCommMonCat.of (Coordinates ι J)
  have hc := congrArg (fun g : Coordinates ι J →*₀ (T ⨿ A : PointedCommMonCat) =>
    affineMap (A := B) (B := T ⨿ A) g) (torusCoaction_map ι p q I J f tm h)
  have hl := affineMap_comp (A := B) (B := A) (C := T ⨿ A) f (torusCoaction ι p I)
  have hr := affineMap_comp (A := B) (B := S ⨿ B) (C := T ⨿ A)
    (torusCoaction ι q J) (coprod.map (tm : S ⟶ T) (f : B ⟶ A))
  have he := hl.symm.trans (hc.trans hr)
  unfold localScale
  rw [Category.assoc, he, ← Category.assoc, pair_map]

/-- Coordinate permutations identify the corresponding effective split tori. -/
def torusPermutation (σ : Equiv.Perm ι) (p : ι) : torus ι p ≅ torus ι (σ p) :=
  spec.mapIso (torusReindexIso ι σ p).op

/-- The effective torus action is compatible with every chart permutation. -/
theorem localScale_permutation (σ : Equiv.Perm ι) (p i : ι)
    {X : PointedMonoidScheme.Scheme.{u}} (t : X ⟶ torus ι p) (a : X ⟶ intersection ι {i}) :
    localScale ι p {i} t a ≫ chartPermutation ι σ i =
      localScale ι (σ p) {σ i} (t ≫ (torusPermutation ι σ p).hom) (a ≫ chartPermutation ι σ i) :=
  localScale_map ι p (σ p) {i} {σ i} (chartReindex ι σ i) (torusReindexIso ι σ p).hom
    (monomialCharacter_reindex ι σ p i) t a

/-- Equivariance descends through the actual projective chart cover. -/
theorem scale_permutation (σ : Equiv.Perm ι) (p : ι) {X : PointedMonoidScheme.Scheme.{u}}
    (t : X ⟶ torus ι p) (f : X ⟶ projective ι) :
    scale ι f p t ≫ permutation ι σ =
      scale ι (f ≫ permutation ι σ) (σ p) (t ≫ (torusPermutation ι σ p).hom) := by
  apply cover_hom_ext (fun i => X.restrict (sourceOpen ι f i)) X
    (fun i => X.ofRestrict (sourceOpen ι f i)) (source_cover ι f)
  intro i
  rw [← Category.assoc, source_scale, scale_natural]
  have hf : X.ofRestrict (sourceOpen ι f i) ≫ (f ≫ permutation ι σ) =
      (sourceLift ι f i ≫ chartPermutation ι σ i) ≫ chart ι (σ i) := by
    rw [← Category.assoc, ← sourceLift_fac, Category.assoc, chart_permutation, Category.assoc]
  rw [hf, scale_chart]
  unfold sourceScale
  rw [Category.assoc, chart_permutation, ← Category.assoc, localScale_permutation]
  simp only [Category.assoc]

/-- The actual product action commutes with coordinate permutations and their torus change. -/
theorem action_permutation (σ : Equiv.Perm ι) (p : ι) :
    action ι p ≫ permutation ι σ =
      prod.map (torusPermutation ι σ p).hom (permutation ι σ) ≫ action ι (σ p) := by
  rw [action_comp, prod.map_fst, prod.map_snd, ← scale_permutation]
  rfl

/-- The global product action restricts to the actual monomial coaction on each chart. -/
theorem action_chart (p i : ι) :
    prod.map (𝟙 (torus ι p)) (chart ι i) ≫ action ι p =
      localScale ι p {i} (prod.fst : torus ι p ⨯ intersection ι {i} ⟶ torus ι p) prod.snd ≫ chart ι i := by
  rw [action_comp, prod.map_fst, prod.map_snd, Category.comp_id, scale_chart]

end TorusAction

end PointedMonoidProjectiveSpace
