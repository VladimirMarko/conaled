import Applications.Geometry.PointedMonoidProjectiveSpace
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Standard projective charts and the native graded-polynomial Proj -/

noncomputable section
open scoped BigOperators
open CategoryTheory CategoryTheory.Limits
universe u v
namespace ProjectiveSpaceMonoidComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (ι : Type u) [DecidableEq ι]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The existing standard homogeneous grading, without a replacement grading record. -/
abbrev grading := MvPolynomial.homogeneousSubmodule ι ℤ

/-- The independent native Proj of the homogeneous polynomial ring. -/
def ordinaryProjective : AlgebraicGeometry.Scheme.{u} := AlgebraicGeometry.Proj (grading ι)

/-- The native degree-zero localization at a homogeneous coordinate. -/
abbrev ChartRing (i : ι) :=
  HomogeneousLocalization (grading ι) (Submonoid.powers (MvPolynomial.X i))

/-- Affine coordinates obtained by setting the pivot homogeneous coordinate to one. -/
def dehomogenize (i : ι) : MvPolynomial ι ℤ →+* MvPolynomial {j : ι // j ≠ i} ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun j =>
    if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩)

@[simp] theorem dehomogenize_pivot (i : ι) : dehomogenize ι i (MvPolynomial.X i) = 1 := by
  simp [dehomogenize]

@[simp] theorem dehomogenize_other (i : ι) (j : {j : ι // j ≠ i}) :
    dehomogenize ι i (MvPolynomial.X j.val) = MvPolynomial.X j := by
  simp [dehomogenize, j.property]

/-- Evaluation at pivot one extends to the whole localization. -/
def localizedDehomogenize (i : ι) :
    Localization (Submonoid.powers (MvPolynomial.X i : MvPolynomial ι ℤ)) →+*
      MvPolynomial {j : ι // j ≠ i} ℤ :=
  IsLocalization.lift (M := Submonoid.powers (MvPolynomial.X i))
    (g := dehomogenize ι i) (by
    rintro ⟨_, k, rfl⟩
    simp)

/-- Dehomogenization restricted to the actual degree-zero subring. -/
def fromChartRing (i : ι) : ChartRing ι i →+* MvPolynomial {j : ι // j ≠ i} ℤ :=
  (localizedDehomogenize ι i).comp
    (algebraMap (ChartRing ι i) (Localization (Submonoid.powers (MvPolynomial.X i))))

/-- The native homogeneous fraction X_j / X_i. -/
def homogeneousRatio (i j : ι) : ChartRing ι i :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X ℤ j⟩
      den := ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℤ i⟩
      den_mem := ⟨1, pow_one _⟩ }

/-- The polynomial chart maps to native degree-zero fractions. -/
def toChartRing (i : ι) : MvPolynomial {j : ι // j ≠ i} ℤ →+* ChartRing ι i :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun j => homogeneousRatio ι i j.val)

@[simp] theorem fromChartRing_ratio (i j : ι) :
    fromChartRing ι i (homogeneousRatio ι i j) = dehomogenize ι i (MvPolynomial.X j) := by
  change localizedDehomogenize ι i (Localization.mk (MvPolynomial.X j)
    ⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩) = _
  rw [Localization.mk_eq_mk'_apply]
  unfold localizedDehomogenize
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp

/-- Evaluating homogeneous ratios at pivot one recovers every affine polynomial. -/
theorem fromChartRing_toChartRing (i : ι) :
    (fromChartRing ι i).comp (toChartRing ι i) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [toChartRing]
  · intro j
    simp [toChartRing]

omit [DecidableEq ι] in
/-- Homogeneous evaluation scales by the declared degree, proved on the actual support. -/
theorem homogeneous_eval_scale {S : Type v} [CommRing S] (f : ℤ →+* S)
    (x : ι → S) (t : S) {p : MvPolynomial ι ℤ} {n : ℕ} (hp : p.IsHomogeneous n) :
    MvPolynomial.eval₂ f (fun j => t * x j) p = t ^ n * MvPolynomial.eval₂ f x p := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring

/-- The ambient localization retaining fractions of every degree. -/
abbrev Ambient (i : ι) := Localization (Submonoid.powers (MvPolynomial.X i : MvPolynomial ι ℤ))

def pivotUnit (i : ι) : (Ambient ι i)ˣ :=
  (IsLocalization.map_units (M := Submonoid.powers (MvPolynomial.X i : MvPolynomial ι ℤ)) (Ambient ι i) ⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩).unit

omit [DecidableEq ι] in
@[simp] theorem pivotUnit_val (i : ι) :
    (pivotUnit ι i : Ambient ι i) = algebraMap (MvPolynomial ι ℤ) (Ambient ι i) (MvPolynomial.X i) :=
  IsUnit.unit_spec _

omit [DecidableEq ι] in
/-- Native homogeneous ratios agree with ordinary localized fractions. -/
theorem homogeneousRatio_val (i j : ι) :
    (homogeneousRatio ι i j).val =
      algebraMap (MvPolynomial ι ℤ) (Ambient ι i) (MvPolynomial.X j) *
        ((pivotUnit ι i)⁻¹ : (Ambient ι i)ˣ) := by
  rw [homogeneousRatio, HomogeneousLocalization.val_mk, Localization.mk_eq_mk'_apply]
  apply IsLocalization.mk'_eq_iff_eq_mul.mpr
  change _ = _ * algebraMap (MvPolynomial ι ℤ) (Ambient ι i) (MvPolynomial.X i)
  rw [← pivotUnit_val, mul_assoc, Units.inv_mul, mul_one]

/-- The chart composite evaluates all homogeneous variables at their normalized ratios. -/
theorem chart_dehomogenize_val (i : ι) (p : MvPolynomial ι ℤ) :
    (toChartRing ι i (dehomogenize ι i p)).val =
      MvPolynomial.eval₂ (Int.castRingHom (Ambient ι i))
        (fun j => ((pivotUnit ι i)⁻¹ : (Ambient ι i)ˣ) *
          algebraMap (MvPolynomial ι ℤ) (Ambient ι i) (MvPolynomial.X j)) p := by
  have he : (algebraMap (ChartRing ι i) (Ambient ι i)).comp
      ((toChartRing ι i).comp (dehomogenize ι i)) =
      MvPolynomial.eval₂Hom (Int.castRingHom (Ambient ι i))
        (fun j => ((pivotUnit ι i)⁻¹ : (Ambient ι i)ˣ) *
          algebraMap (MvPolynomial ι ℤ) (Ambient ι i) (MvPolynomial.X j)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize, toChartRing]
    · intro j
      by_cases hj : j = i
      · subst j
        simp [← pivotUnit_val]
      · simp [dehomogenize, toChartRing, hj, homogeneousRatio_val, mul_comm]
  exact congrArg (fun f : MvPolynomial ι ℤ →+* Ambient ι i => f p) he

/-- Setting the pivot to one sends every allowed denominator to one. -/
theorem dehomogenize_denominator (i : ι) (d : MvPolynomial ι ℤ)
    (hd : d ∈ Submonoid.powers (MvPolynomial.X i)) : dehomogenize ι i d = 1 := by
  obtain ⟨k, rfl⟩ := hd
  simp

/-- Native homogeneous fractions dehomogenize by evaluating their numerator. -/
theorem fromChartRing_mk (i : ι)
    (r : HomogeneousLocalization.NumDenSameDeg (grading ι)
      (Submonoid.powers (MvPolynomial.X i))) :
    fromChartRing ι i (HomogeneousLocalization.mk r) = dehomogenize ι i r.num := by
  change localizedDehomogenize ι i (Localization.mk r.num ⟨r.den, r.den_mem⟩) = _
  rw [Localization.mk_eq_mk'_apply]
  unfold localizedDehomogenize
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  rw [dehomogenize_denominator ι i r.den r.den_mem, one_mul]

/-- Normalizing a homogeneous polynomial is multiplication by the inverse pivot degree. -/
theorem homogeneous_chart_val (i : ι) {p : MvPolynomial ι ℤ} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    (toChartRing ι i (dehomogenize ι i p)).val =
      (((pivotUnit ι i)⁻¹ : (Ambient ι i)ˣ) : Ambient ι i) ^ n *
        algebraMap (MvPolynomial ι ℤ) (Ambient ι i) p := by
  rw [chart_dehomogenize_val, homogeneous_eval_scale ι _ _ _ hp]
  congr 1
  have he : MvPolynomial.eval₂Hom (Int.castRingHom (Ambient ι i))
      (fun j => algebraMap (MvPolynomial ι ℤ) (Ambient ι i) (MvPolynomial.X j)) =
      algebraMap (MvPolynomial ι ℤ) (Ambient ι i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro j
      simp
  exact congrArg (fun f : MvPolynomial ι ℤ →+* Ambient ι i => f p) he

/-- Rehomogenizing dehomogenized degree-zero fractions recovers the native subring. -/
theorem toChartRing_fromChartRing (i : ι) :
    (toChartRing ι i).comp (fromChartRing ι i) = RingHom.id _ := by
  apply RingHom.ext
  intro z
  obtain ⟨r, rfl⟩ := HomogeneousLocalization.mk_surjective z
  apply HomogeneousLocalization.val_injective
  change (toChartRing ι i (fromChartRing ι i (HomogeneousLocalization.mk r))).val = _
  rw [fromChartRing_mk, homogeneous_chart_val ι i r.num.property]
  simp only [RingHom.id_apply]
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk'_apply]
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  have hd := homogeneous_chart_val ι i r.den.property
  rw [dehomogenize_denominator ι i r.den r.den_mem, map_one,
    HomogeneousLocalization.val_one] at hd
  calc
    _ = algebraMap (MvPolynomial ι ℤ) (Ambient ι i) r.num *
        ((((pivotUnit ι i)⁻¹ : (Ambient ι i)ˣ) : Ambient ι i) ^ r.deg *
          algebraMap (MvPolynomial ι ℤ) (Ambient ι i) r.den) := by ring
    _ = _ := by rw [← hd, mul_one]

/-- The native Proj chart ring is independently recovered as a polynomial ring. -/
def chartRingEquiv (i : ι) : MvPolynomial {j : ι // j ≠ i} ℤ ≃+* ChartRing ι i :=
  RingEquiv.ofRingHom (toChartRing ι i) (fromChartRing ι i)
    (toChartRing_fromChartRing ι i) (fromChartRing_toChartRing ι i)

/-- Native scheme identification of a projective coordinate open with its chart ring. -/
def nativeChartIso (i : ι) :
    (AlgebraicGeometry.Proj.basicOpen (grading ι) (MvPolynomial.X i)).toScheme ≅
      AlgebraicGeometry.Spec (.of (ChartRing ι i)) :=
  AlgebraicGeometry.Proj.basicOpenIsoSpec (grading ι) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℤ i) Nat.zero_lt_one

/-- The actual native Proj chart inclusion. -/
def nativeChart (i : ι) : AlgebraicGeometry.Spec (.of (ChartRing ι i)) ⟶ ordinaryProjective ι :=
  AlgebraicGeometry.Proj.awayι (grading ι) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℤ i) Nat.zero_lt_one

omit [DecidableEq ι] in
/-- Coordinate opens cover the independently constructed Proj. -/
theorem nativeChart_cover :
    (⨆ i, AlgebraicGeometry.Proj.basicOpen (grading ι) (MvPolynomial.X i)) = ⊤ := by
  apply AlgebraicGeometry.Proj.iSup_basicOpen_eq_top'
  · intro i
    exact ⟨1, MvPolynomial.isHomogeneous_X ℤ i⟩
  · let S := Algebra.adjoin (grading ι 0) (Set.range (MvPolynomial.X : ι → MvPolynomial ι ℤ))
    apply top_unique
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => exact S.add_mem hp hq
    | mul_X p i hp => exact S.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

variable [Fintype ι]

/-- Contracted monoid algebra of a projective chart agrees with the native Proj chart ring. -/
def contractedChartIso (i : ι) :
    PointedMonoidAlgebra.extensionFunctor.obj
      (.of (PointedMonoidProjectiveFan.Coordinates ι {i})) ≅ CommRingCat.of (ChartRing ι i) :=
  PointedMonoidAlgebra.extensionFunctor.mapIso (PointedMonoidProjectiveFan.affineCoordinateIso ι i) ≪≫
    RingEquiv.toCommRingCatIso (PointedMonoidAffineSpace.polynomialEquiv {j : ι // j ≠ i}) ≪≫
    RingEquiv.toCommRingCatIso (chartRingEquiv ι i)

/-- The contracted chart comparison preserves each named homogeneous ratio. -/
theorem contractedChartIso_ratio (i : ι) (j : {j : ι // j ≠ i}) :
    (contractedChartIso ι i).hom
      (PointedMonoidAlgebra.unit _ (PointedMonoidProjectiveFan.ratioCoordinate ι {i} i
        (Finset.mem_singleton_self i) j.val)) = homogeneousRatio ι i j.val := by
  change toChartRing ι i (PointedMonoidAffineSpace.polynomialEquiv _
    (PointedMonoidAlgebra.map (PointedMonoidProjectiveFan.affineCoordinateIso ι i).hom
      (PointedMonoidAlgebra.unit _ (PointedMonoidProjectiveFan.ratioCoordinate ι {i} i
        (Finset.mem_singleton_self i) j.val)))) = _
  have h : (PointedMonoidProjectiveFan.affineCoordinateIso ι i).hom
      (PointedMonoidProjectiveFan.ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j.val) =
      PointedMonoidAffineSpace.coordinate j := PointedMonoidProjectiveFan.affineCoordinateIso_ratio ι i j
  simp only [ConcreteCategory.hom] at h
  rw [PointedMonoidAlgebra.map_unit, h, PointedMonoidAffineSpace.polynomialEquiv_coordinate]
  simp [toChartRing]

/-- Global ring extension identifies the intrinsic maximal chart with the native Proj chart. -/
def chartComparison (i : ι) :
    PointedMonoidAtlasExtension.extension (PointedMonoidProjectiveSpace.intersection ι {i}) ≅
      AlgebraicGeometry.Spec (.of (ChartRing ι i)) :=
  PointedMonoidAtlasExtension.affineComparison (.of (PointedMonoidProjectiveFan.Coordinates ι {i})) ≪≫
    AlgebraicGeometry.Scheme.Spec.mapIso (contractedChartIso ι i).symm.op

/-- The ordinary map from an extended intrinsic chart into the independent Proj. -/
def chartMap (i : ι) :
    PointedMonoidAtlasExtension.extension (PointedMonoidProjectiveSpace.intersection ι {i}) ⟶
      ordinaryProjective ι := (chartComparison ι i).hom ≫ nativeChart ι i

/-- The native double-coordinate homogeneous localization. -/
abbrev PairRing (i j : ι) := HomogeneousLocalization (grading ι)
  (Submonoid.powers (MvPolynomial.X i * MvPolynomial.X j))

/-- Native restriction from a coordinate chart to a double intersection. -/
def pairMap (i j : ι) : ChartRing ι i →+* PairRing ι i j :=
  HomogeneousLocalization.awayMap (grading ι) (MvPolynomial.isHomogeneous_X ℤ j) rfl

omit [DecidableEq ι] [Fintype ι] in
/-- The native localization denominator is exactly the named homogeneous ratio. -/
theorem pair_localization_element (i j : ι) :
    HomogeneousLocalization.Away.isLocalizationElem
      (MvPolynomial.isHomogeneous_X ℤ i) (MvPolynomial.isHomogeneous_X ℤ j) =
        homogeneousRatio ι i j := by
  apply HomogeneousLocalization.val_injective
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
    homogeneousRatio, HomogeneousLocalization.val_mk]

omit [DecidableEq ι] [Fintype ι] in
/-- The native pair chart is a principal localization at the coordinate ratio. -/
theorem pair_isLocalization (i j : ι) :
    letI := (pairMap ι i j).toAlgebra
    IsLocalization.Away (homogeneousRatio ι i j) (PairRing ι i j) := by
  have h := HomogeneousLocalization.Away.isLocalization_mul (𝒜 := grading ι)
    (MvPolynomial.isHomogeneous_X ℤ i) (MvPolynomial.isHomogeneous_X ℤ j) rfl Nat.one_ne_zero
  rwa [pair_localization_element] at h

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem homogeneousRatio_self (i : ι) : homogeneousRatio ι i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [homogeneousRatio, HomogeneousLocalization.val_mk, Localization.mk_self_mk]

/-- The chart comparison includes the pivot ratio, whose value is one. -/
theorem contractedChartIso_ratio_all (i j : ι) :
    (contractedChartIso ι i).hom
      (PointedMonoidAlgebra.unit _ (PointedMonoidProjectiveFan.ratioCoordinate ι {i} i
        (Finset.mem_singleton_self i) j)) = homogeneousRatio ι i j := by
  by_cases h : j = i
  · subst j
    simp
  · exact contractedChartIso_ratio ι i ⟨j, h⟩

/-- The chart ring comparison with explicit carrier types for localization transport. -/
def contractedChartEquiv (i : ι) :
    PointedMonoidAlgebra.Extension (PointedMonoidProjectiveFan.Coordinates ι {i}) ≃+* ChartRing ι i :=
  (contractedChartIso ι i).commRingCatIsoToRingEquiv

/-- The contracted pointed denominator is exactly the native Proj localization denominator. -/
theorem contractedChartIso_denominators (i j : ι) :
    (PointedMonoidLocalization.ringDenominators
      (Submonoid.powers (PointedMonoidProjectiveFan.denominator ι {i} {i, j} i
        (Finset.mem_singleton_self i)))).map
      (contractedChartEquiv ι i).toMonoidHom =
        Submonoid.powers (homogeneousRatio ι i j) := by
  simp only [PointedMonoidLocalization.ringDenominators, Submonoid.map_powers,
    PointedMonoidProjectiveFan.denominator_pair]
  congr 1
  exact contractedChartIso_ratio_all ι i j

/-- The two independent localized rings agree by their localization universal properties. -/
def pairLocalizationEquiv (i j : ι) :
    PointedMonoidLocalization.RingLocalization
      (Submonoid.powers (PointedMonoidProjectiveFan.denominator ι {i} {i, j} i
        (Finset.mem_singleton_self i))) ≃+* PairRing ι i j := by
  letI := (pairMap ι i j).toAlgebra
  letI := pair_isLocalization ι i j
  exact IsLocalization.ringEquivOfRingEquiv
    (PointedMonoidLocalization.RingLocalization
      (Submonoid.powers (PointedMonoidProjectiveFan.denominator ι {i} {i, j} i
        (Finset.mem_singleton_self i)))) (PairRing ι i j)
    (contractedChartEquiv ι i) (contractedChartIso_denominators ι i j)

/-- The contracted intrinsic double overlap is the native Proj double-chart ring. -/
def pairContractedIso (i j : ι) :
    PointedMonoidAlgebra.extensionFunctor.obj
      (.of (PointedMonoidProjectiveFan.Coordinates ι {i, j})) ≅ CommRingCat.of (PairRing ι i j) :=
  PointedMonoidAlgebra.extensionFunctor.mapIso
    (PointedMonoidProjectiveFan.localizationIso ι (by simp : ({i} : Finset ι) ⊆ {i, j})
      i (Finset.mem_singleton_self i)).symm ≪≫
    RingEquiv.toCommRingCatIso (PointedMonoidLocalization.ringEquiv
      (Submonoid.powers (PointedMonoidProjectiveFan.denominator ι {i} {i, j} i
        (Finset.mem_singleton_self i)))) ≪≫
    RingEquiv.toCommRingCatIso
      (R := PointedMonoidLocalization.RingLocalization
        (Submonoid.powers (PointedMonoidProjectiveFan.denominator ι {i} {i, j} i
          (Finset.mem_singleton_self i)))) (pairLocalizationEquiv ι i j)

private theorem ringHom'_comp {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    (f ≫ g).hom' = g.hom'.comp f.hom' := rfl

/-- The double-overlap ring comparison commutes with the first supplied chart map. -/
theorem pairContractedIso_inclusion (i j : ι)
    (a : PointedMonoidProjectiveFan.Coordinates ι {i}) :
    (pairContractedIso ι i j).hom (PointedMonoidAlgebra.unit _
      (PointedMonoidProjectiveFan.inclusion ι (by simp : ({i} : Finset ι) ⊆ {i, j}) a)) =
      pairMap ι i j ((contractedChartIso ι i).hom (PointedMonoidAlgebra.unit _ a)) := by
  simp only [pairContractedIso, Iso.trans_hom, ConcreteCategory.hom,
    RingEquiv.toCommRingCatIso_hom, Functor.mapIso_hom, Iso.symm_hom,
    PointedMonoidAlgebra.extensionFunctor]
  simp only [ringHom'_comp, RingHom.comp_apply]
  dsimp only [CommRingCat.ofHom, ConcreteCategory.ofHom]
  rw [PointedMonoidAlgebra.map_unit]
  have h := PointedMonoidProjectiveFan.localizationIso_inv_inclusion ι
    (by simp : ({i} : Finset ι) ⊆ {i, j}) i (Finset.mem_singleton_self i) a
  simp only [ConcreteCategory.hom] at h
  rw [h]
  change pairLocalizationEquiv ι i j
    (PointedMonoidLocalization.extensionToLocalization _
      (PointedMonoidAlgebra.unit _ (PointedMonoidLocalization.of _ a))) = _
  rw [PointedMonoidLocalization.extensionToLocalization_unit_of]
  let := (pairMap ι i j).toAlgebra
  let := pair_isLocalization ι i j
  exact IsLocalization.ringEquivOfRingEquiv_eq (contractedChartIso_denominators ι i j) _

/-- Native restriction from the other coordinate chart to the same double intersection. -/
def pairMapRight (i j : ι) : ChartRing ι j →+* PairRing ι i j :=
  HomogeneousLocalization.awayMap (grading ι) (MvPolynomial.isHomogeneous_X ℤ i)
    (mul_comm (MvPolynomial.X i) (MvPolynomial.X j))

omit [DecidableEq ι] [Fintype ι] in
/-- The named ratio uses the native homogeneous fraction constructor. -/
theorem homogeneousRatio_eq_awayMk (i j : ι) : homogeneousRatio ι i j =
    HomogeneousLocalization.Away.mk (grading ι) (MvPolynomial.isHomogeneous_X ℤ i)
      1 (MvPolynomial.X j) (by simpa using MvPolynomial.isHomogeneous_X ℤ j) := by
  apply HomogeneousLocalization.val_injective
  simp [homogeneousRatio, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk]

omit [DecidableEq ι] [Fintype ι] in
/-- The first-chart ratio in the common ambient double localization. -/
theorem pairMap_ratio_val (i j k : ι) :
    (pairMap ι i j (homogeneousRatio ι i k)).val =
      Localization.mk (S := Submonoid.powers
        (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial ι ℤ)) (MvPolynomial.X k * MvPolynomial.X j)
        ⟨MvPolynomial.X i * MvPolynomial.X j, ⟨1, pow_one _⟩⟩ := by
  rw [homogeneousRatio_eq_awayMk]
  unfold pairMap
  rw [HomogeneousLocalization.awayMap_mk]
  simp [HomogeneousLocalization.Away.val_mk]

omit [DecidableEq ι] [Fintype ι] in
/-- The second-chart ratio in the same ambient double localization. -/
theorem pairMapRight_ratio_val (i j k : ι) :
    (pairMapRight ι i j (homogeneousRatio ι j k)).val =
      Localization.mk (S := Submonoid.powers
        (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial ι ℤ)) (MvPolynomial.X k * MvPolynomial.X i)
        ⟨MvPolynomial.X i * MvPolynomial.X j, ⟨1, pow_one _⟩⟩ := by
  rw [homogeneousRatio_eq_awayMk]
  unfold pairMapRight
  rw [HomogeneousLocalization.awayMap_mk]
  simp [HomogeneousLocalization.Away.val_mk]

/-- Actual native chart transition ratios satisfy the coordinate-change equation. -/
theorem pair_ratio_relation (i j k : ι) :
    pairMapRight ι i j (homogeneousRatio ι j k) * pairMap ι i j (homogeneousRatio ι i j) =
      pairMap ι i j (homogeneousRatio ι i k) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, pairMapRight_ratio_val, pairMap_ratio_val,
    pairMap_ratio_val, Localization.mk_mul, Localization.mk_eq_mk_iff]
  rw [Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, one_mul, Submonoid.coe_mul]
  ring

/-- The double-chart comparison sends every first-pivot ratio to its native fraction. -/
theorem pairContractedIso_ratio_left (i j k : ι) :
    (pairContractedIso ι i j).hom (PointedMonoidAlgebra.unit _
      (PointedMonoidProjectiveFan.ratioCoordinate ι {i, j} i (by simp) k)) =
        pairMap ι i j (homogeneousRatio ι i k) := by
  have h := pairContractedIso_inclusion ι i j
    (PointedMonoidProjectiveFan.ratioCoordinate ι {i} i (Finset.mem_singleton_self i) k)
  simp only [PointedMonoidProjectiveFan.inclusion_ratioCoordinate] at h
  exact h.trans (congrArg (pairMap ι i j) (contractedChartIso_ratio_all ι i k))

/-- The same comparison also respects the other actual chart's ratios. -/
theorem pairContractedIso_ratio_right (i j k : ι) :
    (pairContractedIso ι i j).hom (PointedMonoidAlgebra.unit _
      (PointedMonoidProjectiveFan.ratioCoordinate ι {i, j} j (by simp) k)) =
        pairMapRight ι i j (homogeneousRatio ι j k) := by
  let F := (pairContractedIso ι i j).hom.hom
  have hl (l : ι) : F (PointedMonoidAlgebra.unit _
      (PointedMonoidProjectiveFan.ratioCoordinate ι {i, j} i (by simp) l)) =
        pairMap ι i j (homogeneousRatio ι i l) := pairContractedIso_ratio_left ι i j l
  have hu : IsUnit (pairMap ι i j (homogeneousRatio ι i j)) := by
    rw [← hl j]
    exact ((PointedMonoidProjectiveFan.ratioCoordinate_isUnit ι {i, j} i j
      (by simp) (by simp)).map (PointedMonoidAlgebra.unit _)).map F
  apply hu.mul_left_inj.mp
  change F _ * pairMap ι i j (homogeneousRatio ι i j) = _
  calc
    _ = F (PointedMonoidAlgebra.unit _
        (PointedMonoidProjectiveFan.ratioCoordinate ι {i, j} i (by simp) k)) := by
      rw [← hl j, ← map_mul F]
      rw [← (PointedMonoidAlgebra.unit (PointedMonoidProjectiveFan.Coordinates ι {i, j})).map_mul]
      rw [PointedMonoidProjectiveFan.ratioCoordinate_relation]
    _ = pairMap ι i j (homogeneousRatio ι i k) := hl k
    _ = _ := (pair_ratio_relation ι i j k).symm

/-- The first supplied inclusion commutes as a ring homomorphism. -/
theorem pair_ring_left (i j : ι) :
    (pairContractedIso ι i j).hom.hom.comp (PointedMonoidAlgebra.map
      (PointedMonoidProjectiveFan.inclusion ι (by simp : ({i} : Finset ι) ⊆ {i, j}))) =
        (pairMap ι i j).comp (contractedChartIso ι i).hom.hom := by
  apply PointedMonoidAlgebra.hom_ext
  intro a
  exact (congrArg (pairContractedIso ι i j).hom.hom
    (PointedMonoidAlgebra.map_unit (PointedMonoidProjectiveFan.inclusion ι
      (by simp : ({i} : Finset ι) ⊆ {i, j})) a)).trans (pairContractedIso_inclusion ι i j a)

/-- The other supplied inclusion commutes, proved from its free ratio generators. -/
theorem pair_ring_right (i j : ι) :
    (pairContractedIso ι i j).hom.hom.comp (PointedMonoidAlgebra.map
      (PointedMonoidProjectiveFan.inclusion ι (by simp : ({j} : Finset ι) ⊆ {i, j}))) =
        (pairMapRight ι i j).comp (contractedChartIso ι j).hom.hom := by
  apply PointedMonoidAlgebra.homEquiv.injective
  apply PointedMonoidProjectiveFan.coordinateHom_ext ι j
  intro k
  change (pairContractedIso ι i j).hom.hom
      (PointedMonoidAlgebra.map (PointedMonoidProjectiveFan.inclusion ι
        (by simp : ({j} : Finset ι) ⊆ {i, j}))
        (PointedMonoidAlgebra.unit _ (PointedMonoidProjectiveFan.ratioCoordinate ι {j} j
          (Finset.mem_singleton_self j) k.val))) = _
  rw [PointedMonoidAlgebra.map_unit, PointedMonoidProjectiveFan.inclusion_ratioCoordinate]
  exact (pairContractedIso_ratio_right ι i j k.val).trans
    (congrArg (pairMapRight ι i j) (contractedChartIso_ratio_all ι j k.val).symm)

private theorem specIso_natural {A B A' B' : CommRingCat.{u}} (eA : A ≅ A') (eB : B ≅ B')
    (f : A ⟶ B) (g : A' ⟶ B') (h : f ≫ eB.hom = eA.hom ≫ g) :
    AlgebraicGeometry.Spec.map f ≫ AlgebraicGeometry.Spec.map eA.inv =
      AlgebraicGeometry.Spec.map eB.inv ≫ AlgebraicGeometry.Spec.map g := by
  rw [← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_comp]
  congr 1
  apply (cancel_mono eB.hom).mp
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Extension of the actual intrinsic double chart agrees with the native double chart. -/
def pairComparison (i j : ι) :
    PointedMonoidAtlasExtension.extension (PointedMonoidProjectiveSpace.intersection ι {i, j}) ≅
      AlgebraicGeometry.Spec (.of (PairRing ι i j)) :=
  PointedMonoidAtlasExtension.affineComparison (.of (PointedMonoidProjectiveFan.Coordinates ι {i, j})) ≪≫
    AlgebraicGeometry.Scheme.Spec.mapIso (pairContractedIso ι i j).symm.op

private theorem affineComparison_iso_natural
    {A B : PointedMonoidAlgebra.PointedCommMonCat.{u}} {R S : CommRingCat.{u}}
    (eA : PointedMonoidAlgebra.extensionFunctor.obj A ≅ R)
    (eB : PointedMonoidAlgebra.extensionFunctor.obj B ≅ S)
    (f : A ⟶ B) (g : R ⟶ S)
    (h : CommRingCat.ofHom (PointedMonoidAlgebra.map f) ≫ eB.hom = eA.hom ≫ g) :
    PointedMonoidAtlasExtension.map (PointedMonoidScheme.Scheme.affineMap f) ≫
        (PointedMonoidAtlasExtension.affineComparison A ≪≫
          AlgebraicGeometry.Scheme.Spec.mapIso eA.symm.op).hom =
      (PointedMonoidAtlasExtension.affineComparison B ≪≫
          AlgebraicGeometry.Scheme.Spec.mapIso eB.symm.op).hom ≫ AlgebraicGeometry.Spec.map g := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    PointedMonoidAtlasExtension.affineComparison_natural, Category.assoc]
  change (PointedMonoidAtlasExtension.affineComparison B).hom ≫
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (PointedMonoidAlgebra.map f)) ≫
        AlgebraicGeometry.Spec.map eA.inv) = _
  rw [specIso_natural eA eB _ g h]
  exact (Category.assoc _ _ _).symm

/-- The first actual scheme overlap map commutes with native Proj charts. -/
theorem pair_comparison_left (i j : ι) :
    PointedMonoidAtlasExtension.map (PointedMonoidProjectiveSpace.restriction ι
      (by simp : ({i} : Finset ι) ⊆ {i, j})) ≫ (chartComparison ι i).hom =
      (pairComparison ι i j).hom ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom (pairMap ι i j)) := by
  apply affineComparison_iso_natural
  apply CommRingCat.hom_ext
  exact pair_ring_left ι i j

/-- The second actual scheme overlap map uses the same native double chart. -/
theorem pair_comparison_right (i j : ι) :
    PointedMonoidAtlasExtension.map (PointedMonoidProjectiveSpace.restriction ι
      (by simp : ({j} : Finset ι) ⊆ {i, j})) ≫ (chartComparison ι j).hom =
      (pairComparison ι i j).hom ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom (pairMapRight ι i j)) := by
  apply affineComparison_iso_natural
  apply CommRingCat.hom_ext
  exact pair_ring_right ι i j

omit [DecidableEq ι] [Fintype ι] in
/-- The native chart maps agree on their actual double-coordinate open. -/
theorem native_overlap (i j : ι) :
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (pairMap ι i j)) ≫ nativeChart ι i =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (pairMapRight ι i j)) ≫ nativeChart ι j := by
  unfold pairMap pairMapRight nativeChart
  rw [AlgebraicGeometry.Proj.SpecMap_awayMap_awayι,
    AlgebraicGeometry.Proj.SpecMap_awayMap_awayι]

/-- The extended intrinsic charts agree as maps to the independent native Proj. -/
theorem chartMap_overlap (i j : ι) :
    PointedMonoidAtlasExtension.map (PointedMonoidProjectiveSpace.restriction ι
      (by simp : ({i} : Finset ι) ⊆ {i, j})) ≫ chartMap ι i =
    PointedMonoidAtlasExtension.map (PointedMonoidProjectiveSpace.restriction ι
      (by simp : ({j} : Finset ι) ⊆ {i, j})) ≫ chartMap ι j := by
  simp only [chartMap, ← Category.assoc]
  rw [pair_comparison_left, pair_comparison_right, Category.assoc, Category.assoc, native_overlap]

open PointedMonoidAtlasExtension

/-- The actual ordinary open cover obtained by extending the intrinsic chart cover. -/
def extendedCover : (extension (PointedMonoidProjectiveSpace.projective ι)).OpenCover :=
  mapOpenCover (fun i => PointedMonoidProjectiveSpace.intersection ι {i})
    (PointedMonoidProjectiveSpace.projective ι) (PointedMonoidProjectiveSpace.chart ι)
    (PointedMonoidProjectiveSpace.charts_surjective ι)

/-- Chart compatibility is checked on the actual extended overlap pullbacks. -/
theorem chartMap_compatible (i j : ι) :
    pullback.fst ((extendedCover ι).f i) ((extendedCover ι).f j) ≫ chartMap ι i =
      pullback.snd ((extendedCover ι).f i) ((extendedCover ι).f j) ≫ chartMap ι j := by
  apply (cancel_epi (glueOverlapIso (PointedMonoidProjectiveSpace.Gluing.data ι)
    (fun a => (PointedMonoidProjectiveSpace.intersection ι {a}).locallyAffine) i j).hom).mp
  change (glueOverlapIso (PointedMonoidProjectiveSpace.Gluing.data ι)
      (fun a => (PointedMonoidProjectiveSpace.intersection ι {a}).locallyAffine) i j).hom ≫
        pullback.fst _ _ ≫ chartMap ι i =
    (glueOverlapIso (PointedMonoidProjectiveSpace.Gluing.data ι)
      (fun a => (PointedMonoidProjectiveSpace.intersection ι {a}).locallyAffine) i j).hom ≫
        pullback.snd _ _ ≫ chartMap ι j
  rw [← Category.assoc, ← Category.assoc, glueOverlapIso_hom_fst, glueOverlapIso_hom_snd,
    PointedMonoidProjectiveSpace.glueOverlapLeft_eq, PointedMonoidProjectiveSpace.glueOverlapRight_eq]
  exact chartMap_overlap ι i j

/-- Ordinary open-cover descent constructs the global map to native Proj. -/
def comparison : extension (PointedMonoidProjectiveSpace.projective ι) ⟶ ordinaryProjective ι :=
  (extendedCover ι).glueMorphisms (chartMap ι) (chartMap_compatible ι)

@[simp] theorem chart_comparison (i : ι) :
    map (PointedMonoidProjectiveSpace.chart ι i) ≫ comparison ι = chartMap ι i :=
  (extendedCover ι).ι_glueMorphisms _ _ i

instance nativeChart_open (i : ι) : AlgebraicGeometry.IsOpenImmersion (nativeChart ι i) := by
  unfold nativeChart
  infer_instance

/-- The independent native coordinate chart cover, without supplied surjectivity data. -/
def nativeCover : (ordinaryProjective ι).OpenCover where
  I₀ := ι
  X i := AlgebraicGeometry.Spec (.of (ChartRing ι i))
  f := nativeChart ι
  mem₀ := by
    rw [AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => inferInstance⟩
    intro p
    have hp : p ∈ (⨆ i, AlgebraicGeometry.Proj.basicOpen (grading ι) (MvPolynomial.X i)) := by
      rw [nativeChart_cover]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    rw [← AlgebraicGeometry.Proj.opensRange_awayι (grading ι) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X ℤ i) Nat.zero_lt_one] at hi
    exact ⟨i, hi⟩

/-- Native Proj identifies the actual double-chart pullback with its product localization. -/
def nativeOverlapIso (i j : ι) :
    AlgebraicGeometry.Spec (.of (PairRing ι i j)) ≅ pullback (nativeChart ι i) (nativeChart ι j) :=
  (AlgebraicGeometry.Proj.pullbackAwayιIso (grading ι)
    (MvPolynomial.isHomogeneous_X ℤ i) Nat.zero_lt_one
    (MvPolynomial.isHomogeneous_X ℤ j) Nat.zero_lt_one rfl).symm

omit [DecidableEq ι] [Fintype ι] in
@[reassoc] theorem nativeOverlapIso_hom_fst (i j : ι) :
    (nativeOverlapIso ι i j).hom ≫ pullback.fst _ _ =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (pairMap ι i j)) :=
  AlgebraicGeometry.Proj.pullbackAwayιIso_inv_fst _ _ _ _ _ _

omit [DecidableEq ι] [Fintype ι] in
@[reassoc] theorem nativeOverlapIso_hom_snd (i j : ι) :
    (nativeOverlapIso ι i j).hom ≫ pullback.snd _ _ =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (pairMapRight ι i j)) :=
  AlgebraicGeometry.Proj.pullbackAwayιIso_inv_snd _ _ _ _ _ rfl

/-- The inverse chart comparisons agree on the supplied native double chart. -/
theorem inverse_overlap (i j : ι) :
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (pairMap ι i j)) ≫
        (chartComparison ι i).inv ≫ map (PointedMonoidProjectiveSpace.chart ι i) =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (pairMapRight ι i j)) ≫
        (chartComparison ι j).inv ≫ map (PointedMonoidProjectiveSpace.chart ι j) := by
  apply (cancel_epi (pairComparison ι i j).hom).mp
  rw [← Category.assoc, ← pair_comparison_left, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← pair_comparison_right, Category.assoc, Iso.hom_inv_id_assoc,
    ← map_comp, ← map_comp, PointedMonoidProjectiveSpace.overlap_condition]

/-- Compatibility on the actual native Proj pullbacks, derived from localization. -/
theorem inverse_compatible (i j : ι) :
    pullback.fst ((nativeCover ι).f i) ((nativeCover ι).f j) ≫
        (chartComparison ι i).inv ≫ map (PointedMonoidProjectiveSpace.chart ι i) =
      pullback.snd ((nativeCover ι).f i) ((nativeCover ι).f j) ≫
        (chartComparison ι j).inv ≫ map (PointedMonoidProjectiveSpace.chart ι j) := by
  apply (cancel_epi (nativeOverlapIso ι i j).hom).mp
  change (nativeOverlapIso ι i j).hom ≫ pullback.fst _ _ ≫ _ =
    (nativeOverlapIso ι i j).hom ≫ pullback.snd _ _ ≫ _
  rw [nativeOverlapIso_hom_fst_assoc, nativeOverlapIso_hom_snd_assoc]
  exact inverse_overlap ι i j

/-- Native Proj open-cover descent constructs the inverse without comparison assumptions. -/
def inverse : ordinaryProjective ι ⟶ extension (PointedMonoidProjectiveSpace.projective ι) :=
  (nativeCover ι).glueMorphisms
    (fun i => (chartComparison ι i).inv ≫ map (PointedMonoidProjectiveSpace.chart ι i))
    (inverse_compatible ι)

@[simp] theorem nativeChart_inverse (i : ι) :
    nativeChart ι i ≫ inverse ι =
      (chartComparison ι i).inv ≫ map (PointedMonoidProjectiveSpace.chart ι i) :=
  (nativeCover ι).ι_glueMorphisms _ _ i

theorem comparison_inverse : comparison ι ≫ inverse ι = 𝟙 _ := by
  apply (extendedCover ι).hom_ext
  intro i
  change map (PointedMonoidProjectiveSpace.chart ι i) ≫ comparison ι ≫ inverse ι =
    map (PointedMonoidProjectiveSpace.chart ι i) ≫ 𝟙 _
  rw [← Category.assoc, chart_comparison]
  simp only [chartMap, Category.assoc, nativeChart_inverse, Iso.hom_inv_id_assoc,
    Category.comp_id]

theorem inverse_comparison : inverse ι ≫ comparison ι = 𝟙 _ := by
  apply (nativeCover ι).hom_ext
  intro i
  change nativeChart ι i ≫ inverse ι ≫ comparison ι = nativeChart ι i ≫ 𝟙 _
  rw [← Category.assoc, nativeChart_inverse, Category.assoc, chart_comparison]
  simp only [chartMap, Iso.inv_hom_id_assoc, Category.comp_id]

/-- Ring extension of the intrinsic finite projective atlas is native polynomial Proj. -/
def comparisonIso : extension (PointedMonoidProjectiveSpace.projective ι) ≅ ordinaryProjective ι where
  hom := comparison ι
  inv := inverse ι
  hom_inv_id := comparison_inverse ι
  inv_hom_id := inverse_comparison ι

/-- The global isomorphism preserves each named homogeneous-coordinate chart. -/
theorem comparisonIso_chart (i : ι) :
    map (PointedMonoidProjectiveSpace.chart ι i) ≫ (comparisonIso ι).hom =
      (chartComparison ι i).hom ≫ nativeChart ι i := chart_comparison ι i

/-- The comparison is over the recovered integer base in the same universe. -/
theorem comparisonIso_base :
    (comparisonIso ι).hom ≫ AlgebraicGeometry.specULiftZIsTerminal.from (ordinaryProjective ι) =
      toIntegerBase (PointedMonoidProjectiveSpace.projective ι) :=
  AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _

/-- Native one-variable homogeneous Proj recovers the integer base through intrinsic P⁰. -/
def nativeZeroIso : ordinaryProjective (Fin 1) ≅ AlgebraicGeometry.Spec (.of (ULift.{0} ℤ)) :=
  (comparisonIso (Fin 1)).symm ≪≫
    extensionFunctor.mapIso PointedMonoidProjectiveSpace.zeroDimensionalIso ≪≫ baseComparison

/-- Native two-variable Proj recovers the independently named ordinary integral P¹. -/
def nativeLineIso : ordinaryProjective (Fin 2) ≅ OrdinaryProjectiveLine.projectiveLine ℤ :=
  (comparisonIso (Fin 2)).symm ≪≫
    extensionFunctor.mapIso PointedMonoidProjectiveSpace.lineComparisonIso ≪≫
      PointedMonoidProjectiveLine.comparisonIso

/-- The named-line recovery commutes with extension of the intrinsic P¹ comparison. -/
theorem nativeLineIso_comparison :
    (comparisonIso (Fin 2)).hom ≫ nativeLineIso.hom =
      map PointedMonoidProjectiveSpace.lineComparisonIso.hom ≫
        PointedMonoidProjectiveLine.comparisonIso.hom := by
  simp only [nativeLineIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
    Functor.mapIso_hom]
  rfl

/-- The native Proj coordinate permutation, characterized below on its homogeneous charts. -/
def ordinaryPermutation (σ : Equiv.Perm ι) : ordinaryProjective ι ⟶ ordinaryProjective ι :=
  (comparisonIso ι).inv ≫ map (PointedMonoidProjectiveSpace.permutation ι σ) ≫ (comparisonIso ι).hom

/-- Ring extension intertwines the actual intrinsic and ordinary permutations. -/
theorem extension_permutation (σ : Equiv.Perm ι) :
    map (PointedMonoidProjectiveSpace.permutation ι σ) ≫ (comparisonIso ι).hom =
      (comparisonIso ι).hom ≫ ordinaryPermutation ι σ := by
  simp [ordinaryPermutation]

@[simp] theorem ordinaryPermutation_refl : ordinaryPermutation ι (Equiv.refl ι) = 𝟙 _ := by
  simp [ordinaryPermutation]

/-- Ordinary permutation composition follows from the checked intrinsic maps and comparison. -/
theorem ordinaryPermutation_trans (σ τ : Equiv.Perm ι) :
    ordinaryPermutation ι (σ.trans τ) = ordinaryPermutation ι σ ≫ ordinaryPermutation ι τ := by
  simp [ordinaryPermutation, PointedMonoidProjectiveSpace.permutation_trans, map_comp, Category.assoc]

/-- The explicit pullback on the native homogeneous chart ring. -/
def ordinaryChartReindex (σ : Equiv.Perm ι) (i : ι) : ChartRing ι (σ i) →+* ChartRing ι i :=
  (contractedChartIso ι i).hom.hom.comp
    ((PointedMonoidAlgebra.map (PointedMonoidProjectiveFan.chartReindex ι σ i)).comp
      (contractedChartIso ι (σ i)).inv.hom)

/-- The permuted chart comparison is induced by its actual contracted ring map. -/
theorem chartComparison_permutation (σ : Equiv.Perm ι) (i : ι) :
    map (PointedMonoidProjectiveSpace.chartPermutation ι σ i) ≫ (chartComparison ι (σ i)).hom =
      (chartComparison ι i).hom ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom (ordinaryChartReindex ι σ i)) := by
  apply affineComparison_iso_natural
  have h := (contractedChartIso ι (σ i)).hom_inv_id_assoc
    (CommRingCat.ofHom (PointedMonoidAlgebra.map (PointedMonoidProjectiveFan.chartReindex ι σ i)) ≫
      (contractedChartIso ι i).hom)
  exact h.symm

/-- Native homogeneous chart maps transform with the named coordinate permutation. -/
theorem nativeChart_permutation (σ : Equiv.Perm ι) (i : ι) :
    nativeChart ι i ≫ ordinaryPermutation ι σ =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (ordinaryChartReindex ι σ i)) ≫ nativeChart ι (σ i) := by
  apply (cancel_epi (chartComparison ι i).hom).mp
  rw [← Category.assoc]
  have h := comparisonIso_chart ι i
  rw [← h, Category.assoc, ← extension_permutation, ← Category.assoc, ← map_comp,
    PointedMonoidProjectiveSpace.chart_permutation, map_comp, Category.assoc, comparisonIso_chart,
    ← Category.assoc, chartComparison_permutation, Category.assoc]

open scoped TensorProduct
open PointedMonoidAlgebra PointedMonoidProjectiveFan

/-- Extension of every chart monomial coaction is its character-coordinate pure tensor. -/
theorem coaction_tensor (p : ι) (I : Finset ι) (a : Coordinates ι I) :
    (coproductTensorIso (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})) (.of (Coordinates ι I))).hom.hom
      (PointedMonoidAlgebra.map (torusCoaction ι p I) (unit (Coordinates ι I) a)) =
    unit (PointedMonoidTorus.Characters {j : ι // j ≠ p})
        (monomialCharacter ι p I a) ⊗ₜ[ℤ] unit (Coordinates ι I) a := by
  let T := PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})
  let A := PointedCommMonCat.of (Coordinates ι I)
  let e : Extension (T ⨿ A : PointedCommMonCat) →+* Extension T ⊗[ℤ] Extension A :=
    (coproductTensorIso T A).hom.hom
  rw [map_unit]
  change e (unit (T ⨿ A : PointedCommMonCat)
    ((coprod.inl : T ⟶ T ⨿ A) (monomialCharacter ι p I a) * (coprod.inr : A ⟶ T ⨿ A) a)) = _
  have hu : unit (T ⨿ A : PointedCommMonCat)
      ((coprod.inl : T ⟶ T ⨿ A) (monomialCharacter ι p I a) * (coprod.inr : A ⟶ T ⨿ A) a) =
      unit (T ⨿ A : PointedCommMonCat) ((coprod.inl : T ⟶ T ⨿ A) (monomialCharacter ι p I a)) *
        unit (T ⨿ A : PointedCommMonCat) ((coprod.inr : A ⟶ T ⨿ A) a) :=
    (unit (T ⨿ A : PointedCommMonCat)).map_mul' _ _
  have he : e
      (unit (T ⨿ A : PointedCommMonCat) ((coprod.inl : T ⟶ T ⨿ A) (monomialCharacter ι p I a)) *
        unit (T ⨿ A : PointedCommMonCat) ((coprod.inr : A ⟶ T ⨿ A) a)) =
      e (unit (T ⨿ A : PointedCommMonCat) ((coprod.inl : T ⟶ T ⨿ A) (monomialCharacter ι p I a))) *
        e (unit (T ⨿ A : PointedCommMonCat) ((coprod.inr : A ⟶ T ⨿ A) a)) := e.map_mul' _ _
  have hl : e (unit (T ⨿ A : PointedCommMonCat)
      ((coprod.inl : T ⟶ T ⨿ A) (monomialCharacter ι p I a))) =
      unit T (monomialCharacter ι p I a) ⊗ₜ[ℤ] (1 : Extension A) := coproductTensorIso_inl_unit T A _
  have hr : e (unit (T ⨿ A : PointedCommMonCat) ((coprod.inr : A ⟶ T ⨿ A) a)) =
      (1 : Extension T) ⊗ₜ[ℤ] unit A a := coproductTensorIso_inr_unit T A _
  apply ((congrArg e hu).trans he).trans
  rw [hl, hr]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

/-- The ordinary effective split torus uses its integral character algebra. -/
abbrev ordinaryTorus (p : ι) :=
  AlgebraicGeometry.Spec (CommRingCat.of (AddMonoidAlgebra ℤ ({j : ι // j ≠ p} →₀ ℤ)))

/-- The canonical product comparison uses the already proved extension preservation. -/
def actionProductComparison (p : ι) :
    extension (PointedMonoidProjectiveSpace.TorusAction.torus ι p ⨯ PointedMonoidProjectiveSpace.projective ι) ≅
      ordinaryTorus ι p ⨯ ordinaryProjective ι :=
  productComparisonIso _ _ ≪≫ prod.mapIso (PointedMonoidTorus.extensionIso {j : ι // j ≠ p}) (comparisonIso ι)

/-- The ordinary action is induced by the proved global extension and its canonical comparisons.
The local ring operation is certified by `coaction_tensor`. -/
def ordinaryAction (p : ι) : ordinaryTorus ι p ⨯ ordinaryProjective ι ⟶ ordinaryProjective ι :=
  (actionProductComparison ι p).inv ≫ map (PointedMonoidProjectiveSpace.TorusAction.action ι p) ≫
    (comparisonIso ι).hom

/-- The ordinary action commutes with the full geometric ring extension on actual products. -/
theorem extension_action (p : ι) :
    map (PointedMonoidProjectiveSpace.TorusAction.action ι p) ≫ (comparisonIso ι).hom =
      (actionProductComparison ι p).hom ≫ ordinaryAction ι p := by
  simp [ordinaryAction]

/-- The native chart permutation sends each homogeneous ratio to its relabeled ratio. -/
theorem ordinaryChartReindex_ratio (σ : Equiv.Perm ι) (i j : ι) :
    ordinaryChartReindex ι σ i (homogeneousRatio ι (σ i) (σ j)) = homogeneousRatio ι i j := by
  have hinv : (contractedChartEquiv ι (σ i)).symm (homogeneousRatio ι (σ i) (σ j)) =
      unit (Coordinates ι {σ i}) (PointedMonoidProjectiveFan.ratioCoordinate ι {σ i} (σ i)
        (Finset.mem_singleton_self _) (σ j)) := by
    apply (contractedChartEquiv ι (σ i)).injective
    rw [RingEquiv.apply_symm_apply]
    exact (contractedChartIso_ratio_all ι (σ i) (σ j)).symm
  change contractedChartEquiv ι i (PointedMonoidAlgebra.map
    (PointedMonoidProjectiveFan.chartReindex ι σ i)
    ((contractedChartEquiv ι (σ i)).symm (homogeneousRatio ι (σ i) (σ j)))) = _
  rw [hinv, map_unit, PointedMonoidProjectiveFan.chartReindex_ratio]
  exact contractedChartIso_ratio_all ι i j

/-- On every projective chart the ordinary action is the independently constructed Spec coaction.
The source carries the canonical product and affine comparisons. -/
theorem extension_action_chart (p i : ι) :
    map (prod.map (𝟙 (PointedMonoidProjectiveSpace.TorusAction.torus ι p))
      (PointedMonoidProjectiveSpace.chart ι i)) ≫ (actionProductComparison ι p).hom ≫ ordinaryAction ι p =
    (productComparisonIso (PointedMonoidProjectiveSpace.TorusAction.torus ι p)
      (PointedMonoidProjectiveSpace.intersection ι {i})).hom ≫
      prod.map (affineComparison (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}))).hom
        (affineComparison (.of (Coordinates ι {i}))).hom ≫
      ordinaryAffineOperation (A := .of (PointedMonoidTorus.Characters {j : ι // j ≠ p}))
        (B := .of (Coordinates ι {i})) (C := .of (Coordinates ι {i}))
        (PointedMonoidProjectiveFan.torusCoaction ι p {i}) ≫
      (AlgebraicGeometry.Scheme.Spec.mapIso (contractedChartIso ι i).symm.op).hom ≫ nativeChart ι i := by
  rw [← extension_action, ← Category.assoc, ← map_comp, PointedMonoidProjectiveSpace.TorusAction.action_chart,
    map_comp, Category.assoc, comparisonIso_chart]
  change map (PointedMonoidProjectiveSpace.TorusAction.localScale ι p {i} prod.fst prod.snd) ≫
    (affineComparison (.of (Coordinates ι {i}))).hom ≫
    (AlgebraicGeometry.Scheme.Spec.mapIso (contractedChartIso ι i).symm.op).hom ≫ nativeChart ι i = _
  rw [← Category.assoc, ← Category.assoc]
  have h := map_affineOperation (A := .of (PointedMonoidTorus.Characters {j : ι // j ≠ p}))
    (B := .of (Coordinates ι {i})) (C := .of (Coordinates ι {i}))
    (PointedMonoidProjectiveFan.torusCoaction ι p {i})
  unfold PointedMonoidProjectiveSpace.TorusAction.localScale
  rw [h]
  simp only [Category.assoc]

/-- The ordinary torus map is the integral character-basis change induced by relabeling. -/
def ordinaryTorusPermutation (σ : Equiv.Perm ι) (p : ι) : ordinaryTorus ι p ⟶ ordinaryTorus ι (σ p) :=
  (PointedMonoidTorus.extensionIso {j : ι // j ≠ p}).inv ≫
    map (PointedMonoidProjectiveSpace.TorusAction.torusPermutation ι σ p).hom ≫
      (PointedMonoidTorus.extensionIso {j : ι // j ≠ σ p}).hom

@[simp, reassoc] theorem actionProductComparison_fst (p : ι) :
    (actionProductComparison ι p).hom ≫ prod.fst =
      map prod.fst ≫ (PointedMonoidTorus.extensionIso {j : ι // j ≠ p}).hom := by
  simp only [actionProductComparison, Iso.trans_hom, prod.mapIso_hom, Category.assoc, prod.map_fst]
  rw [← Category.assoc, productComparisonIso_fst]

@[simp, reassoc] theorem actionProductComparison_snd (p : ι) :
    (actionProductComparison ι p).hom ≫ prod.snd = map prod.snd ≫ (comparisonIso ι).hom := by
  simp only [actionProductComparison, Iso.trans_hom, prod.mapIso_hom, Category.assoc, prod.map_snd]
  rw [← Category.assoc, productComparisonIso_snd]

/-- Product comparison is natural for the simultaneous projective and torus permutation. -/
theorem actionProductComparison_permutation (σ : Equiv.Perm ι) (p : ι) :
    (actionProductComparison ι p).hom ≫ prod.map (ordinaryTorusPermutation ι σ p) (ordinaryPermutation ι σ) =
      map (prod.map (PointedMonoidProjectiveSpace.TorusAction.torusPermutation ι σ p).hom
        (PointedMonoidProjectiveSpace.permutation ι σ)) ≫ (actionProductComparison ι (σ p)).hom := by
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, actionProductComparison_fst_assoc,
      actionProductComparison_fst, ordinaryTorusPermutation, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← Category.assoc, ← PointedMonoidAtlasExtension.map_comp,
      ← PointedMonoidAtlasExtension.map_comp, prod.map_fst]
  · simp only [Category.assoc, prod.map_snd, actionProductComparison_snd_assoc,
      actionProductComparison_snd, ordinaryPermutation, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← Category.assoc, ← PointedMonoidAtlasExtension.map_comp,
      ← PointedMonoidAtlasExtension.map_comp, prod.map_snd]

/-- Ordinary projective permutations preserve the ordinary action after the torus basis change. -/
theorem ordinaryAction_permutation (σ : Equiv.Perm ι) (p : ι) :
    ordinaryAction ι p ≫ ordinaryPermutation ι σ =
      prod.map (ordinaryTorusPermutation ι σ p) (ordinaryPermutation ι σ) ≫ ordinaryAction ι (σ p) := by
  apply (cancel_epi (actionProductComparison ι p).hom).mp
  rw [← Category.assoc, ← extension_action, Category.assoc, ← extension_permutation,
    ← Category.assoc, ← map_comp, PointedMonoidProjectiveSpace.TorusAction.action_permutation,
    map_comp, Category.assoc, extension_action, ← Category.assoc,
    ← actionProductComparison_permutation, Category.assoc]

/-- The native Proj-to-named-P¹ comparison preserves both published ordinary affine charts. -/
theorem nativeLineIso_chart (i : Fin 2) :
    map (PointedMonoidProjectiveSpace.lineChartIso i).hom ≫
      map (PointedMonoidProjectiveSpace.chart (Fin 2) i) ≫ (comparisonIso (Fin 2)).hom ≫ nativeLineIso.hom =
        PointedMonoidProjectiveLine.lineComparison.hom ≫ OrdinaryProjectiveLine.chart ℤ (decide (i = 1)) := by
  have h : (PointedMonoidProjectiveSpace.lineChartIso i).hom ≫
      PointedMonoidProjectiveSpace.chart (Fin 2) i ≫ PointedMonoidProjectiveSpace.lineComparisonIso.hom =
        PointedMonoidProjectiveLine.chart (decide (i = 1)) := by
    change _ ≫ _ ≫ PointedMonoidProjectiveSpace.lineComparison = _
    rw [PointedMonoidProjectiveSpace.chart_lineComparison]
    simp [PointedMonoidProjectiveSpace.lineChartMap]
  rw [nativeLineIso_comparison]
  rw [← Category.assoc, ← Category.assoc, ← map_comp, ← map_comp]
  rw [← Category.assoc] at h
  rw [h]
  exact PointedMonoidProjectiveLine.chart_comparison _

end ProjectiveSpaceMonoidComparison
