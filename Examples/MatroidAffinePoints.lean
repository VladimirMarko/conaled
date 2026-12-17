import Applications.Geometry.OrderedAffineQuadric
import Applications.Geometry.OrderedFieldPoints
import Applications.Geometry.OrderedKrasnerPoints
import Examples.MatroidCoefficients
import Examples.MatroidChartOverlap

/-! # Affine ordered points, unit pivots and labelled support -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidAffinePoints
open CategoryTheory Applications.Matroid Coefficients PluckerBand PluckerCharts.FieldChart
  MatroidCharts MatroidChartOverlap MatroidCoefficients

def integral := ((quadricChart .p12).symm integralOverlap.val).primitive

theorem nonunit_pivot :
    pair .p14 ∈ integral.toClass.support ∧
    ¬ ∃ g : BandScheme.affine ℤ ⟶ chartSpace (pair .p14),
      g ≫ geometryChart _ = affinePointEquiv ℤ (Fin 4) 2 integral.toClass := by
  rw [affinePointEquiv_in_chart]
  change (2 : ℤ) ≠ 0 ∧ ¬ IsUnit (2 : ℤ)
  norm_num [Int.isUnit_iff]

theorem support_loss :
    (integral.toClass.map modTwo).support ⊂ integral.toClass.support ∧
    affinePointEquiv (ZMod 2) (Fin 4) 2 (integral.toClass.map modTwo) =
      BandScheme.specMap modTwo ≫ affinePointEquiv ℤ (Fin 4) 2 integral.toClass := by
  refine ⟨⟨PrimitiveClass.support_map_subset _ _,fun h => ?_⟩,affinePointEquiv_naturality _ _⟩
  exact (h nonunit_pivot.1) killing_numerator_natural.2.2

theorem doubled :
    let p := integral.val.scale 2
    p.Nonzero ∧ ¬ p.Primitive := by
  intro p
  refine ⟨⟨pair .p12,by change (2 : ℤ) * 1 ≠ 0; decide⟩,?_⟩
  rw [Point.primitive_iff]
  rintro ⟨i,hi⟩
  have hu : IsUnit (2 : ℤ) := isUnit_of_mul_isUnit_left hi
  norm_num [Int.isUnit_iff] at hu

theorem zero_rejected :
    ¬ (vertex ℤ (Fin 3) 1).Primitive := by
  simp [Point.primitive_iff,vertex]

/-- No tuple, hence no pivot, but exactly one map from the empty spectrum. -/
theorem trivial_no_pivot :
    let p := vertex (ZMod 1) Empty 1
    p.Primitive ∧ ¬ (∃ j, IsUnit (p.val j)) ∧
      Nonempty (Unique (BandScheme.affine (ZMod 1) ⟶ geometry Empty 1)) := by
  intro p
  refine ⟨Or.inl inferInstance,fun ⟨j,_⟩ => (j 0).elim,?_⟩
  let : IsEmpty (PointedMonoidSheaf.sheafedSpace (ZMod 1)).toPresheafedSpace :=
    inferInstanceAs (IsEmpty (PointedMonoidSpectrum.Prime (ZMod 1)))
  let : Unique (IsomorphismClass Empty 1 (affineBase (ZMod 1)).space.enrichment.sheaf) :=
    emptyClassification Empty 1 (affineSheaf (ZMod 1))
  exact ⟨(classificationEquiv Empty 1 (affineBase (ZMod 1))).symm.unique⟩

theorem zero_rank : Nonempty (Unique (BandScheme.affine ℤ ⟶ geometry Empty 0)) := by
  let := rankZeroClassification Empty (affineBase ℤ)
  exact ⟨(classificationEquiv Empty 0 (affineBase ℤ)).symm.unique⟩

theorem excessive : IsEmpty (BandScheme.affine ℚ ⟶ geometry (Fin 2) 3) :=
  ⟨fun g => (overrank (by simp : Nat.card (Fin 2) < 3)).false
    (g.hom.hom.base (PointedMonoidSpectrum.closedPoint (A := ℚ)))⟩

def linePoint (a : ℚ) : BandScheme.affine ℚ ⟶ geometry (Fin 2) 1 :=
  idyllPointEquiv.symm (StrongCoefficientMatroid.mk (lineCoordinates a) (line_strong a))

theorem unequal_rescaled :
    (lineCoordinates 1).rescale labelUnits = lineCoordinates 2 ∧
      fieldPointEquiv (linePoint 1) ≠ fieldPointEquiv (linePoint 2) := by
  refine ⟨line_label_rescaling,fun h => ?_⟩
  have he := fieldPointEquiv.injective h
  rw [linePoint,linePoint,idyllPointEquiv.symm.injective.eq_iff] at he
  exact line_not_scalarEquivalent (StrongCoefficientMatroid.mk_eq_mk.mp he)

theorem labelled :
    let P := labelledPointEquiv.symm recoveredFixture
    P.ground = fixtureGround ∧ (labelledKrasnerEquiv P).val.IsLoop 2 ∧
      (labelledKrasnerEquiv P).val.IsCircuit {0,1} ∧ 3 ∉ (labelledKrasnerEquiv P).val.E := by
  intro P
  have h : (labelledKrasnerEquiv P).val = recoveredFixture.native := by
    rw [labelledKrasnerEquiv,Equiv.trans_apply,show labelledPointEquiv P = recoveredFixture from
      Equiv.apply_symm_apply _ _]
    rfl
  rw [h]
  exact recoveredFixture_boundaries

open FieldPlucker

def columns : Fin 3 → Fin 2 → ℚ := ![![2,0],![0,1],![1,1]]

private theorem det (x : Fin 2 → Fin 3) : minor columns x =
    columns (x 0) 0 * columns (x 1) 1 - columns (x 0) 1 * columns (x 1) 0 :=
  Matrix.det_fin_two (Matrix.of (fun i j : Fin 2 => columns (x i) j))

theorem pivot : minor columns ![0,1] ≠ 0 := by
  rw [det]
  norm_num [columns]

/-- The order of the columns matters even after normalizing by the pivot two. -/
theorem signed_half :
    let h := (show ∃ x, minor columns x ≠ 0 from ⟨_,pivot⟩)
    let q := (minorTuple columns h).val.normalize ![0,1] (isUnit_iff_ne_zero.mpr pivot)
    fieldPointEquiv (realize q) = rowSubspace columns h ∧
      q.val.val ![1,2] = -1/2 ∧ q.val.val ![2,1] = 1/2 := by
  intro h q
  obtain ⟨he,hm⟩ := fieldPointEquiv_normalize columns h pivot
  refine ⟨he,?_,?_⟩
  all_goals
    unfold q
    rw [hm]
    rw [det,det]
    norm_num [columns]

theorem quadric_point :
    affinePointEquiv ℤ (Fin 4) 2 (Six.extendPrimitive (PluckerBandFamilies.chartPrimitive integralOverlap.val)).toClass ≫ quadricGeometryIso.hom =
      Six.sixPointEquiv ℤ (Quotient.mk _ (PluckerBandFamilies.chartPrimitive integralOverlap.val)) :=
  Six.extension_classifier (PluckerBandFamilies.chartPrimitive integralOverlap.val)

end Examples.MatroidAffinePoints
