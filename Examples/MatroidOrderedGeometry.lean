import Applications.Geometry.OrderedQuadricGeometry
import Examples.MatroidOrderedCharts

/-! # Tests of the ordered Plücker atlas and its four-label comparison -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidOrderedGeometry
open CategoryTheory Applications.Matroid Coefficients PluckerBand
  MatroidOrderedCharts MatroidChartOverlap PluckerCharts.FieldChart

/-- The zero denominator leaves an empty open, even over a ring with zero divisors. -/
theorem zero_range :
    Set.range (BandScheme.finiteLocalization (fun _ : Unit => (0 : ZMod 6))
      {()}).hom.hom.base = ∅ := by
  rw [BandScheme.finiteLocalization_range,Finset.prod_singleton]
  exact PointedMonoidSpectrum.basicOpen_zero

def emptyRankZero : chartSpace (Fin.elim0 : Fin 0 → Fin 0) ≅ geometry (Fin 0) 0 :=
  rankZeroIso _

theorem empty_positive_rank : IsEmpty (geometry (Fin 0) 1).toMonoid := overrank (by simp)

theorem excess : IsEmpty (geometry (Fin 2) 3).toMonoid := overrank (by simp)

theorem repeated :
    Set.range (geometryChart (fun _ : Fin 2 => (0 : Fin 4))).hom.hom.base = ∅ :=
  repeated_empty _ (fun h => (by decide : (0 : Fin 2) ≠ 1) (h rfl))

theorem odd :
    let σ := Equiv.swap (0 : Fin 3) 1
    let c := rankThree.val.normalize (Sum.inr ∘ σ) (rankThree.permute_unit σ)
    c.val.val Sum.inr = -1 ∧ realize c = realize rankThree :=
  ⟨odd_permutation.1,(realize_normalize _ _).symm⟩

/-- Project the ordered chart and change the pivot on the six-chart side. -/
theorem rational :
    let q := (quadricChart .p12).symm twoPoint.val
    let t := twoPoint.val.rechart .p14 twoPoint.property
    realize q ≫ quadricGeometryIso.hom = PluckerCharts.realize t ∧ t.val .p12 = 1/2 := by
  intro q t
  constructor
  · rw [quadricGeometryIso_chart,show quadricChart .p12 q = twoPoint.val from
      (quadricChart _).apply_symm_apply _]
    exact PluckerCharts.realize_rechart _ _
  change (1 : ℚ) * (↑twoPoint.property.unit⁻¹ : ℚ) = _
  simp [twoPoint,MatroidCharts.rationalPoint,MatroidCharts.rationalTuple]

/-- The integral point has a unit at 13, but its 14 entry is two. -/
theorem integral_obstruction :
    let p := (quadricChart .p12).symm integralOverlap.val
    let f := BandScheme.specMap ((chartHomEquiv _).symm p)
    ¬ ∃ g : BandScheme.affine ℤ ⟶ patchSpace (pair .p12) {pair .p12,pair .p14},
      g ≫ patchι (pair .p12) {pair .p12,pair .p14} = f := by
  intro p f
  rw [factors_pair_iff]
  unfold f
  rw [BandScheme.globalHom_specMap,← pair_lift_iff]
  exact numerator_nonunit

end Examples.MatroidOrderedGeometry
