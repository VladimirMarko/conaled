import Applications.Geometry.PointedMonoidCoordinateLocalization
import Applications.AlgebraicGeometry.ProjectiveLineFunctions
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # The pointed-monoid projective line

Two named free affine charts meet along the named Laurent chart, with inverse
coordinates. Ring extension is compared to the existing ordinary integral P¹.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits PointedMonoidAlgebra
open PointedMonoidScheme.Scheme AlgebraicGeometry
namespace PointedMonoidProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev affineLine : PointedMonoidScheme.Scheme := affine (.of Free)
abbrev torus : PointedMonoidScheme.Scheme := affine (.of Laurent)

/-- The affine coordinate included as the Laurent generator. -/
def coordinateInclusion : Free →*₀ Laurent := (freeHomEquiv Laurent).symm laurentGenerator

@[simp] theorem coordinateInclusion_generator : coordinateInclusion generator = laurentGenerator :=
  freeHomEquiv_symm_generator _

/-- Sign change on Laurent exponents. -/
def inversionMap : Laurent →*₀ Laurent :=
  WithZero.map' ((AddEquiv.neg ℤ).toMultiplicative.toMonoidHom)

@[simp] theorem inversionMap_exponent (n : ℤ) :
    inversionMap (↑(Multiplicative.ofAdd n : Multiplicative ℤ)) =
      (↑(Multiplicative.ofAdd (-n) : Multiplicative ℤ) : Laurent) := rfl

@[simp] theorem inversionMap_square (x : Laurent) : inversionMap (inversionMap x) = x := by
  induction x using WithZero.recZeroCoe <;> simp [inversionMap]

/-- The inverse coordinate is an actual pointed algebra isomorphism. -/
def inversionAlgebraIso : (.of Laurent : PointedCommMonCat) ≅ .of Laurent where
  hom := inversionMap
  inv := inversionMap
  hom_inv_id := MonoidWithZeroHom.ext inversionMap_square
  inv_hom_id := MonoidWithZeroHom.ext inversionMap_square

/-- Coordinate inversion on the actual Laurent scheme. -/
def inversion : torus ≅ torus := spec.mapIso inversionAlgebraIso.op

@[simp] theorem inversion_square : inversion.hom ≫ inversion.hom = 𝟙 torus :=
  inversion.hom_inv_id

/-- The zero-chart overlap map. -/
def overlap₀ : torus ⟶ affineLine := affineMap coordinateInclusion

/-- Rank-one recovery identifies this named map with the finite-coordinate torus inclusion. -/
theorem overlap₀_rankOne :
    (PointedMonoidTorus.rankOneIso PUnit.unit).inv ≫ PointedMonoidTorus.toAffineSpace PUnit ≫
      (PointedMonoidAffineSpace.rankOneIso PUnit.unit).hom = overlap₀ := by
  change affineMap (PointedMonoidTorus.rankOneCharactersIso PUnit.unit).hom ≫
      affineMap (PointedMonoidTorus.coordinateInclusion PUnit) ≫
        affineMap (PointedMonoidAffineSpace.rankOneCoordinatesIso PUnit.unit).inv = affineMap coordinateInclusion
  rw [← affineMap_comp, ← affineMap_comp]
  congr 1
  apply (freeHomEquiv Laurent).injective
  change (PointedMonoidTorus.rankOneCharactersIso PUnit.unit).hom
    (PointedMonoidTorus.coordinateInclusion PUnit
      ((PointedMonoidAffineSpace.rankOneCoordinatesIso PUnit.unit).inv generator)) = laurentGenerator
  simp [PointedMonoidAffineSpace.rankOneCoordinatesIso,
    PointedMonoidTorus.rankOneCharactersIso, ConcreteCategory.hom, laurentGenerator]

instance overlap₀_isOpenImmersion : SheafedSpace.IsOpenImmersion overlap₀.toHom := by
  rw [← overlap₀_rankOne]
  change SheafedSpace.IsOpenImmersion
    ((forget.mapIso (PointedMonoidTorus.rankOneIso PUnit.unit)).inv ≫
      (PointedMonoidTorus.toAffineSpace PUnit).toHom ≫
        (forget.mapIso (PointedMonoidAffineSpace.rankOneIso PUnit.unit)).hom)
  infer_instance

/-- The infinity-chart overlap map uses the inverse coordinate. -/
def overlapInf : torus ⟶ affineLine := inversion.hom ≫ overlap₀

instance overlapInf_isOpenImmersion : SheafedSpace.IsOpenImmersion overlapInf.toHom := by
  change SheafedSpace.IsOpenImmersion ((forget.mapIso inversion).hom ≫ overlap₀.toHom)
  infer_instance

namespace Gluing

abbrev overlap (a b : Bool) : PointedMonoidScheme.Space :=
  PointedMonoidScheme.Double.overlap affineLine.toSheafedSpace torus.toSheafedSpace a b

/-- The off-diagonal maps are the two supplied Laurent-coordinate inclusions. -/
def arrow (a b : Bool) : overlap a b ⟶ affineLine.toSheafedSpace := by
  cases a <;> cases b
  · exact 𝟙 _
  · exact overlap₀.toHom
  · exact overlapInf.toHom
  · exact 𝟙 _

instance (a b : Bool) : SheafedSpace.IsOpenImmersion (arrow a b) := by
  cases a <;> cases b <;> dsimp [arrow, overlap, PointedMonoidScheme.Double.overlap] <;>
    infer_instance

instance (a b c : Bool) : HasPullback (arrow a b) (arrow a c) := by
  cases a <;> cases b <;> cases c <;>
    dsimp [arrow, overlap, PointedMonoidScheme.Double.overlap] <;> infer_instance

def transition (a b : Bool) : overlap a b ⟶ overlap b a := by
  cases a <;> cases b <;> exact 𝟙 _

/-- Actual maps of the eight repeated-chart triple intersections. -/
def triple (a b c : Bool) : pullback (arrow a b) (arrow a c) ⟶
    pullback (arrow b c) (arrow b a) := by
  cases a <;> cases b <;> cases c <;>
    dsimp [arrow, overlap, PointedMonoidScheme.Double.overlap]
  · exact 𝟙 _
  · exact (pullbackSymmetry (𝟙 _) overlap₀.toHom).hom
  · exact pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  · exact pullback.lift (pullback.fst _ _ ≫ overlapInf.toHom) (pullback.snd _ _)
      (by rw [fst_eq_snd_of_mono_eq]; simp)
  · exact pullback.lift (pullback.fst _ _ ≫ overlap₀.toHom) (pullback.snd _ _)
      (by rw [fst_eq_snd_of_mono_eq]; simp)
  · exact pullback.lift (pullback.fst _ _) (pullback.fst _ _) rfl
  · exact (pullbackSymmetry (𝟙 _) overlapInf.toHom).hom
  · exact 𝟙 _

/-- Native gluing data, with the inverse coordinate in the infinity-chart arrow. -/
def data : SheafedSpace.GlueData PointedCommMonCat where
  J := Bool
  U _ := affineLine.toSheafedSpace
  V ab := overlap ab.1 ab.2
  f := arrow
  f_id a := by cases a <;> dsimp [arrow, overlap, PointedMonoidScheme.Double.overlap] <;> infer_instance
  t := transition
  t_id a := by cases a <;> rfl
  t' := triple
  t_fac a b c := by
    cases a <;> cases b <;> cases c <;>
      simp [triple, arrow, overlap, PointedMonoidScheme.Double.overlap, transition,
        fst_eq_snd_of_mono_eq]
  cocycle a b c := by
    cases a <;> cases b <;> cases c <;>
      apply pullback.hom_ext <;>
      simp [triple, arrow, overlap, PointedMonoidScheme.Double.overlap,
        Category.assoc, fst_eq_snd_of_mono_eq, pullback.condition]
  f_open := by infer_instance

end Gluing

/-- The intrinsic pointed projective line from its actual two affine charts. -/
def projectiveLine : PointedMonoidScheme.Scheme :=
  glue Gluing.data (fun _ => affineLine.locallyAffine)

/-- False is the zero chart; true is the infinity chart. -/
def chart (b : Bool) : affineLine ⟶ projectiveLine :=
  glueι Gluing.data (fun _ => affineLine.locallyAffine) b

instance (b : Bool) : SheafedSpace.IsOpenImmersion (chart b).toHom := by
  exact Gluing.data.ιIsOpenImmersion b

/-- The two actual affine charts cover the intrinsic line. -/
theorem charts_surjective (p : projectiveLine) : ∃ b x, (chart b).toHom.hom.base x = p :=
  glueι_jointly_surjective Gluing.data (fun _ => affineLine.locallyAffine) p

/-- The two Laurent-coordinate maps agree after the chart inclusions. -/
theorem overlap_condition : overlap₀ ≫ chart false = overlapInf ≫ chart true := by
  apply PointedMonoidScheme.Scheme.Hom.ext
  exact (Gluing.data.toGlueData.glue_condition false true).symm.trans (Category.id_comp _)

/-- The supplied Laurent scheme is the actual intersection of the two charts. -/
def overlapPullbackIsLimit : IsLimit (PullbackCone.mk overlap₀ overlapInf overlap_condition) :=
  gluePullbackIsLimit Gluing.data (fun _ => affineLine.locallyAffine) false true

theorem overlap_isPullback : IsPullback overlap₀ overlapInf (chart false) (chart true) :=
  IsPullback.of_isLimit overlapPullbackIsLimit

/-- Descent of two actual chart maps agreeing on the Laurent overlap. -/
def desc {X : PointedMonoidScheme.Scheme} (f g : affineLine ⟶ X)
    (h : overlap₀ ≫ f = overlapInf ≫ g) : projectiveLine ⟶ X :=
  glueDesc Gluing.data (fun _ => affineLine.locallyAffine) (fun b : Bool => if b then g else f) (by
    intro a b
    cases a <;> cases b <;> simp only [Gluing.data, Gluing.arrow, Gluing.transition,
      Bool.false_eq_true, ↓reduceIte, Category.id_comp]
    · exact congrArg PointedMonoidScheme.Scheme.Hom.toHom h
    · exact congrArg PointedMonoidScheme.Scheme.Hom.toHom h.symm)

@[simp] theorem chart_false_desc {X : PointedMonoidScheme.Scheme} (f g : affineLine ⟶ X)
    (h : overlap₀ ≫ f = overlapInf ≫ g) : chart false ≫ desc f g h = f :=
  glueι_desc Gluing.data (fun _ => affineLine.locallyAffine) _ _ false

@[simp] theorem chart_true_desc {X : PointedMonoidScheme.Scheme} (f g : affineLine ⟶ X)
    (h : overlap₀ ≫ f = overlapInf ≫ g) : chart true ≫ desc f g h = g :=
  glueι_desc Gluing.data (fun _ => affineLine.locallyAffine) _ _ true

/-- The named two chart equations determine every morphism out of the line. -/
theorem hom_ext {X : PointedMonoidScheme.Scheme} {f g : projectiveLine ⟶ X}
    (h₀ : chart false ≫ f = chart false ≫ g) (hInf : chart true ≫ f = chart true ≫ g) : f = g := by
  apply glue_hom_ext Gluing.data (fun _ => affineLine.locallyAffine)
  intro b
  cases b
  · exact h₀
  · exact hInf

/-- The intrinsic line satisfies the pushout universal property for all local scheme maps. -/
def pushoutIsColimit : IsColimit (PushoutCocone.mk (chart false) (chart true) overlap_condition) :=
  PushoutCocone.IsColimit.mk overlap_condition
    (fun s => desc s.inl s.inr s.condition)
    (fun s => chart_false_desc s.inl s.inr s.condition)
    (fun s => chart_true_desc s.inl s.inr s.condition)
    (fun s _ h₀ hInf => hom_ext (h₀.trans (chart_false_desc s.inl s.inr s.condition).symm)
      (hInf.trans (chart_true_desc s.inl s.inr s.condition).symm))

theorem isPushout : IsPushout overlap₀ overlapInf (chart false) (chart true) :=
  IsPushout.of_isColimit pushoutIsColimit

/-- Integral extension sends the named coordinate inclusion to polynomial-to-Laurent inclusion. -/
theorem coordinateInclusion_ring :
    laurentEquiv.toRingHom.comp (PointedMonoidAlgebra.map coordinateInclusion) =
      Polynomial.toLaurent.comp polynomialEquiv.toRingHom := by
  apply free_hom_ext
  simp

/-- The Laurent comparison records every integer exponent, including negative exponents. -/
theorem laurentEquiv_unit_exponent (n : ℤ) :
    laurentEquiv (unit Laurent (↑(Multiplicative.ofAdd n : Multiplicative ℤ) : Laurent)) =
      LaurentPolynomial.T n := by
  change (AddMonoidAlgebra.toMultiplicative ℤ ℤ).symm
    (withZeroEquiv (Multiplicative ℤ) (unit Laurent (↑(Multiplicative.ofAdd n : Multiplicative ℤ)))) = _
  rw [withZeroEquiv_unit_coe]
  apply (AddMonoidAlgebra.toMultiplicative ℤ ℤ).injective
  simp only [RingEquiv.apply_symm_apply, MonoidAlgebra.of_apply,
    LaurentPolynomial.T, AddMonoidAlgebra.toMultiplicative_single]

/-- Integral extension sends character inversion to native Laurent-polynomial inversion. -/
theorem inversion_ring :
    laurentEquiv.toRingHom.comp (PointedMonoidAlgebra.map inversionMap) =
      (LaurentPolynomial.invert (R := ℤ)).toRingHom.comp laurentEquiv.toRingHom := by
  apply laurent_hom_ext
  simp only [RingHom.comp_apply, map_unit]
  change laurentEquiv (unit Laurent (inversionMap laurentGenerator)) =
    LaurentPolynomial.invert (laurentEquiv (unit Laurent laurentGenerator))
  rw [laurentEquiv_generator, LaurentPolynomial.invert_T]
  rw [laurentGenerator, inversionMap_exponent]
  exact laurentEquiv_unit_exponent (-1)

/-- The independent ordinary affine chart comparison. -/
def lineRingIso : PointedMonoidBaseExtension.affine Free ≅ OrdinaryProjectiveLine.affineLine ℤ :=
  AlgebraicGeometry.Scheme.Spec.mapIso polynomialEquiv.toCommRingCatIso.symm.op

/-- The independent ordinary Laurent overlap comparison. -/
def torusRingIso : PointedMonoidBaseExtension.affine Laurent ≅ OrdinaryProjectiveLine.torus ℤ :=
  AlgebraicGeometry.Scheme.Spec.mapIso laurentEquiv.toCommRingCatIso.symm.op

/-- The zero-chart comparison respects the actual polynomial/Laurent map. -/
theorem overlap₀_ringComparison :
    PointedMonoidBaseExtension.affineMap coordinateInclusion ≫ lineRingIso.hom =
      torusRingIso.hom ≫ OrdinaryProjectiveLine.overlap₀ ℤ := by
  change Spec.map (CommRingCat.ofHom (PointedMonoidAlgebra.map coordinateInclusion)) ≫
      Spec.map (CommRingCat.ofHom polynomialEquiv.symm.toRingHom) =
    Spec.map (CommRingCat.ofHom laurentEquiv.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom Polynomial.toLaurent)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  apply laurentEquiv.injective
  have h := congrArg (fun f : Extension Free →+* LaurentPolynomial ℤ => f (polynomialEquiv.symm p))
    coordinateInclusion_ring
  simpa using h

/-- The Laurent overlap comparison respects inversion. -/
theorem inversion_ringComparison :
    PointedMonoidBaseExtension.affineMap inversionMap ≫ torusRingIso.hom =
      torusRingIso.hom ≫ (OrdinaryProjectiveLine.inversion ℤ).hom := by
  rw [OrdinaryProjectiveLine.inversion_hom]
  change Spec.map (CommRingCat.ofHom (PointedMonoidAlgebra.map inversionMap)) ≫
      Spec.map (CommRingCat.ofHom laurentEquiv.symm.toRingHom) =
    Spec.map (CommRingCat.ofHom laurentEquiv.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := ℤ)).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  apply laurentEquiv.injective
  have h := congrArg (fun f : Extension Laurent →+* LaurentPolynomial ℤ => f (laurentEquiv.symm p))
    inversion_ring
  simpa using h

open PointedMonoidAtlasExtension

/-- Global ring extension of the named intrinsic affine line. -/
def lineComparison : extension affineLine ≅ OrdinaryProjectiveLine.affineLine ℤ :=
  affineComparison (.of Free) ≪≫ lineRingIso

/-- Global ring extension of the named intrinsic overlap torus. -/
def torusComparison : extension torus ≅ OrdinaryProjectiveLine.torus ℤ :=
  affineComparison (.of Laurent) ≪≫ torusRingIso

theorem overlap₀_comparison :
    map overlap₀ ≫ lineComparison.hom = torusComparison.hom ≫ OrdinaryProjectiveLine.overlap₀ ℤ := by
  rw [lineComparison, torusComparison, Iso.trans_hom, Iso.trans_hom, ← Category.assoc]
  rw [overlap₀, affineComparison_natural (A := .of Free) (B := .of Laurent) coordinateInclusion, Category.assoc, overlap₀_ringComparison]
  simp only [Category.assoc]

theorem inversion_comparison :
    map inversion.hom ≫ torusComparison.hom =
      torusComparison.hom ≫ (OrdinaryProjectiveLine.inversion ℤ).hom := by
  rw [torusComparison, Iso.trans_hom, ← Category.assoc]
  change (map (affineMap (A := .of Laurent) (B := .of Laurent) inversionMap) ≫ _) ≫ _ = _
  rw [affineComparison_natural (A := .of Laurent) (B := .of Laurent) inversionMap, Category.assoc, inversion_ringComparison]
  simp only [Category.assoc]

theorem overlapInf_comparison :
    map overlapInf ≫ lineComparison.hom =
      torusComparison.hom ≫ OrdinaryProjectiveLine.overlapInf ℤ := by
  rw [overlapInf, map_comp, Category.assoc, overlap₀_comparison, ← Category.assoc,
    inversion_comparison, Category.assoc]
  rfl

/-- The actual ordinary two-chart cover obtained by geometric extension. -/
def extendedCover : (extension projectiveLine).OpenCover :=
  mapOpenCover (fun _ : Bool => affineLine) projectiveLine chart charts_surjective

/-- The chart maps into the independent ordinary projective line. -/
def ordinaryChartMap (b : Bool) : extension affineLine ⟶ OrdinaryProjectiveLine.projectiveLine ℤ :=
  lineComparison.hom ≫ OrdinaryProjectiveLine.chart ℤ b

theorem ordinary_overlap : map overlap₀ ≫ ordinaryChartMap false =
    map overlapInf ≫ ordinaryChartMap true := by
  simp only [ordinaryChartMap, OrdinaryProjectiveLine.chart, Bool.false_eq_true,
    ↓reduceIte, ← Category.assoc]
  rw [overlap₀_comparison, overlapInf_comparison, Category.assoc, Category.assoc,
    pushout.condition]

/-- Compatibility is checked on the actual ordinary overlap pullbacks, recovered
from the supplied intrinsic Laurent maps. -/
theorem ordinaryChartMap_compatible (a b : Bool) :
    pullback.fst (extendedCover.f a) (extendedCover.f b) ≫ ordinaryChartMap a =
      pullback.snd (extendedCover.f a) (extendedCover.f b) ≫ ordinaryChartMap b := by
  apply (cancel_epi (glueOverlapIso Gluing.data (fun _ => affineLine.locallyAffine) a b).hom).mp
  change (glueOverlapIso Gluing.data (fun _ => affineLine.locallyAffine) a b).hom ≫
    pullback.fst (map (glueι Gluing.data (fun _ => affineLine.locallyAffine) a))
      (map (glueι Gluing.data (fun _ => affineLine.locallyAffine) b)) ≫ ordinaryChartMap a =
    (glueOverlapIso Gluing.data (fun _ => affineLine.locallyAffine) a b).hom ≫
    pullback.snd (map (glueι Gluing.data (fun _ => affineLine.locallyAffine) a))
      (map (glueι Gluing.data (fun _ => affineLine.locallyAffine) b)) ≫ ordinaryChartMap b
  rw [← Category.assoc, ← Category.assoc, glueOverlapIso_hom_fst, glueOverlapIso_hom_snd]
  cases a <;> cases b
  · rfl
  · exact ordinary_overlap
  · exact ordinary_overlap.symm
  · rfl

/-- Descent constructs the comparison to the independently defined ordinary line. -/
def comparison : extension projectiveLine ⟶ OrdinaryProjectiveLine.projectiveLine ℤ :=
  extendedCover.glueMorphisms ordinaryChartMap ordinaryChartMap_compatible

@[simp] theorem chart_comparison (b : Bool) :
    map (chart b) ≫ comparison = lineComparison.hom ≫ OrdinaryProjectiveLine.chart ℤ b :=
  extendedCover.ι_glueMorphisms _ _ b

/-- The inverse ordinary chart maps agree on their supplied Laurent overlap. -/
theorem inverse_overlap :
    OrdinaryProjectiveLine.overlap₀ ℤ ≫ lineComparison.inv ≫ map (chart false) =
      OrdinaryProjectiveLine.overlapInf ℤ ≫ lineComparison.inv ≫ map (chart true) := by
  apply (cancel_epi torusComparison.hom).mp
  have h₀ : torusComparison.hom ≫ OrdinaryProjectiveLine.overlap₀ ℤ ≫ lineComparison.inv =
      map overlap₀ := by
    rw [← Category.assoc, ← overlap₀_comparison, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hInf : torusComparison.hom ≫ OrdinaryProjectiveLine.overlapInf ℤ ≫ lineComparison.inv =
      map overlapInf := by
    rw [← Category.assoc, ← overlapInf_comparison, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc
    _ = map overlap₀ ≫ map (chart false) := by
      simpa only [Category.assoc] using congrArg (· ≫ map (chart false)) h₀
    _ = map overlapInf ≫ map (chart true) := by
      rw [← map_comp, ← map_comp, overlap_condition]
    _ = _ := by
      simpa only [Category.assoc] using (congrArg (· ≫ map (chart true)) hInf).symm

/-- The pushout property of the independently defined ordinary P¹ supplies the inverse. -/
def inverse : OrdinaryProjectiveLine.projectiveLine ℤ ⟶ extension projectiveLine :=
  pushout.desc (lineComparison.inv ≫ map (chart false))
    (lineComparison.inv ≫ map (chart true)) inverse_overlap

@[simp] theorem ordinaryChart_inverse (b : Bool) :
    OrdinaryProjectiveLine.chart ℤ b ≫ inverse = lineComparison.inv ≫ map (chart b) := by
  cases b <;> simp [OrdinaryProjectiveLine.chart, inverse]

theorem comparison_inverse : comparison ≫ inverse = 𝟙 _ := by
  apply extendedCover.hom_ext
  intro b
  change map (chart b) ≫ comparison ≫ inverse = map (chart b) ≫ 𝟙 _
  rw [← Category.assoc, chart_comparison, Category.assoc, ordinaryChart_inverse,
    Iso.hom_inv_id_assoc, Category.comp_id]

theorem inverse_comparison : inverse ≫ comparison = 𝟙 _ := by
  apply (OrdinaryProjectiveLine.chartCover ℤ).hom_ext
  intro b
  change OrdinaryProjectiveLine.chart ℤ b ≫ inverse ≫ comparison =
    OrdinaryProjectiveLine.chart ℤ b ≫ 𝟙 _
  rw [← Category.assoc, ordinaryChart_inverse, Category.assoc, chart_comparison,
    Iso.inv_hom_id_assoc, Category.comp_id]

/-- Ring extension recovers the named ordinary projective line over the integers. -/
def comparisonIso : extension projectiveLine ≅ OrdinaryProjectiveLine.projectiveLine ℤ where
  hom := comparison
  inv := inverse
  hom_inv_id := comparison_inverse
  inv_hom_id := inverse_comparison

/-- The comparison preserves each of the two named charts. -/
theorem comparisonIso_chart (b : Bool) :
    map (chart b) ≫ comparisonIso.hom = lineComparison.hom ≫ OrdinaryProjectiveLine.chart ℤ b :=
  chart_comparison b

/-- The named pointed base extends to the ordinary integer base. -/
def baseComparison : extension baseScheme ≅ OrdinaryProjectiveLine.base ℤ :=
  affineComparison fOne ≪≫ AlgebraicGeometry.Scheme.Spec.mapIso initialEquiv.toCommRingCatIso.symm.op

/-- The global comparison lies over the canonical integer base. -/
theorem comparisonIso_toBase :
    comparisonIso.hom ≫ OrdinaryProjectiveLine.toBase ℤ =
      map (toBase projectiveLine) ≫ baseComparison.hom :=
  AlgebraicGeometry.specZIsTerminal.hom_ext _ _

/-- The intrinsic projective line cannot be affine: its constructed ring extension
would make the independently defined ordinary integral P¹ affine. -/
theorem not_affine (A : PointedCommMonCat) : ¬ Nonempty (projectiveLine ≅ affine A) := by
  rintro ⟨e⟩
  let e' := comparisonIso.symm ≪≫ extensionFunctor.mapIso e ≪≫ affineComparison A
  have : IsAffine (PointedMonoidBaseExtension.affine A) := by
    change IsAffine (Spec (.of (Extension A)))
    infer_instance
  exact OrdinaryProjectiveLine.not_isAffine ℤ (IsAffine.of_isIso e'.hom)

/-- The zero coordinate map remains available in the full pointed geometry. -/
def zeroCoordinate : Free →*₀ fOne.{0} := (freeHomEquiv fOne).symm 0

def zeroAffine : baseScheme ⟶ affineLine := affineMap zeroCoordinate

def zero : baseScheme ⟶ projectiveLine := zeroAffine ≫ chart false

def infinity : baseScheme ⟶ projectiveLine := zeroAffine ≫ chart true

theorem zeroCoordinate_ring :
    initialEquiv.toRingHom.comp (PointedMonoidAlgebra.map zeroCoordinate) =
      (Polynomial.evalRingHom 0).comp polynomialEquiv.toRingHom := by
  apply free_hom_ext
  change initialEquiv (PointedMonoidAlgebra.map zeroCoordinate (unit Free generator)) =
    Polynomial.evalRingHom (0 : ℤ) (polynomialEquiv (unit Free generator))
  rw [map_unit, show zeroCoordinate generator = 0 from freeHomEquiv_symm_generator _,
    map_zero, map_zero, polynomialEquiv_generator]
  simp

theorem zeroAffine_comparison : map zeroAffine ≫ lineComparison.hom =
    baseComparison.hom ≫ OrdinaryProjectiveLine.zeroAffine ℤ := by
  have h : PointedMonoidBaseExtension.affineMap zeroCoordinate ≫ lineRingIso.hom =
      (AlgebraicGeometry.Scheme.Spec.mapIso initialEquiv.toCommRingCatIso.symm.op).hom ≫
        OrdinaryProjectiveLine.zeroAffine ℤ := by
    change Spec.map (CommRingCat.ofHom (PointedMonoidAlgebra.map zeroCoordinate)) ≫
        Spec.map (CommRingCat.ofHom polynomialEquiv.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom initialEquiv.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    apply initialEquiv.injective
    change initialEquiv (PointedMonoidAlgebra.map zeroCoordinate (polynomialEquiv.symm p)) =
      initialEquiv (initialEquiv.symm (Polynomial.evalRingHom (0 : ℤ) p))
    rw [RingEquiv.apply_symm_apply]
    change (initialEquiv.toRingHom.comp (PointedMonoidAlgebra.map zeroCoordinate))
      (polynomialEquiv.symm p) = _
    rw [zeroCoordinate_ring]
    simp
  rw [zeroAffine, lineComparison, baseComparison, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, affineComparison_natural (A := .of Free) (B := fOne) zeroCoordinate,
    Category.assoc, h]
  simp only [Category.assoc]

/-- Global extension identifies the actual zero section. -/
theorem zero_comparison : map zero ≫ comparisonIso.hom =
    baseComparison.hom ≫ OrdinaryProjectiveLine.zero ℤ := by
  rw [zero, map_comp, Category.assoc, comparisonIso_chart, ← Category.assoc, zeroAffine_comparison]
  rfl

/-- Global extension identifies the actual infinity section. -/
theorem infinity_comparison : map infinity ≫ comparisonIso.hom =
    baseComparison.hom ≫ OrdinaryProjectiveLine.infinity ℤ := by
  rw [infinity, map_comp, Category.assoc, comparisonIso_chart, ← Category.assoc, zeroAffine_comparison]
  rfl

/-- Zero and infinity are distinct actual pointed-scheme maps. -/
theorem zero_ne_infinity : zero ≠ infinity := by
  intro h
  have he := congrArg (fun f : baseScheme ⟶ projectiveLine => map f ≫ comparisonIso.hom) h
  rw [zero_comparison, infinity_comparison] at he
  exact OrdinaryProjectiveLine.zero_ne_infinity ℤ ((cancel_epi baseComparison.hom).mp he)

end PointedMonoidProjectiveLine
