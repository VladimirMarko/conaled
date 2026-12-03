import Applications.Matroid.PluckerChartOverlap
import Examples.MatroidCharts

/-! Actual localized chart transitions and nontrivial ratio observations. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidChartOverlap
open Applications.Matroid Applications.Matroid.Coefficients PluckerCharts MatroidCharts

def twoPoint : OverlapPoint .p12 .p14 ℚ :=
  ⟨rationalPoint 2, by norm_num [rationalPoint, rationalTuple, isUnit_iff_ne_zero]⟩

def twoMap : Hom (OverlapAlgebra .p12 .p14) ℚ :=
  (overlapHomEquiv .p12 .p14).symm twoPoint

theorem transition_two :
    (twoMap.comp (transition .p12 .p14)) (overlapCoordinate .p14 .p12 .p12) = 1/2 := by
  have he := congrArg (fun p : OverlapPoint .p14 .p12 ℚ => p.val.val .p12)
    (transition_evaluation .p12 .p14 twoMap)
  rw [twoMap, Equiv.apply_symm_apply] at he
  change _ = (1 : ℚ) * (↑twoPoint.property.unit⁻¹ : ℚ) at he
  simpa [twoMap, twoPoint, rationalPoint, rationalTuple] using he

theorem transition_roundtrip :
    (twoMap.comp (transition .p12 .p14)).comp (transition .p14 .p12) = twoMap := by
  rw [Hom.comp_assoc, transition_inverse]
  rfl

theorem triple_point :
    ((rationalPoint 2).rechart .p14 (by
      norm_num [rationalPoint, rationalTuple, isUnit_iff_ne_zero])).rechart .p34
      ((rationalPoint 2).rechart_unit .p14 .p34 (by
        norm_num [rationalPoint, rationalTuple, isUnit_iff_ne_zero]) (by
        norm_num [rationalPoint, rationalTuple, isUnit_iff_ne_zero])) =
      (rationalPoint 2).rechart .p34 (by
        norm_num [rationalPoint, rationalTuple, isUnit_iff_ne_zero]) :=
  Chart.rechart_triple _ _ _ _ _

def threePoint : TriplePoint .p12 .p14 .p34 ℚ :=
  ⟨twoPoint, by norm_num [twoPoint, rationalPoint, rationalTuple, isUnit_iff_ne_zero]⟩

def threeMap : Hom (TripleAlgebra .p12 .p14 .p34) ℚ :=
  (tripleHomEquiv .p12 .p14 .p34).symm threePoint

theorem triple_maps_roundtrip :
    ((threeMap.comp (tripleTransition .p12 .p14 .p34)).comp
      (tripleTransition .p14 .p34 .p12)).comp (tripleTransition .p34 .p12 .p14) = threeMap := by
  rw [Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_assoc (tripleTransition .p12 .p14 .p34),
    tripleTransition_cocycle]
  rfl

/-- The noncancellative ring Z/4 has a unit-coordinate overlap as well. -/
def modFourPoint : OverlapPoint .p12 .p13 (ZMod 4) :=
  ⟨(integralPoint 3).map (Hom.ofRingHom (Int.castRingHom (ZMod 4))), by
    refine ⟨⟨3, 3, by decide, by decide⟩, ?_⟩
    rfl⟩

theorem modFour_roundtrip :
    overlapPointEquiv .p13 .p12 (overlapPointEquiv .p12 .p13 modFourPoint) = modFourPoint :=
  (overlapPointEquiv .p12 .p13).symm_apply_apply _

/-- Zero is a unit in the trivial target, so its overlaps remain admitted. -/
def trivialOverlap : OverlapPoint .p12 .p14 (ZMod 1) :=
  ⟨trivialPoint, by
    have h : trivialPoint.val .p14 = 1 := Subsingleton.elim _ _
    rw [h]
    exact isUnit_one⟩

theorem trivial_roundtrip :
    overlapPointEquiv .p14 .p12 (overlapPointEquiv .p12 .p14 trivialOverlap) = trivialOverlap :=
  (overlapPointEquiv .p12 .p14).symm_apply_apply _

def integralOverlap : OverlapPoint .p12 .p13 ℤ :=
  ⟨⟨(fun i => match i with | .p12 => 1 | .p13 => -1 | .p14 => 2 | _ => 0),
    rfl, by simp [quadric, IsNull]⟩, by exact isUnit_neg_one⟩

/-- Coefficient change may kill a numerator while the unit denominator and transition survive. -/
theorem killing_numerator_natural :
    (overlapPointEquiv .p12 .p13 integralOverlap).map modTwo =
      overlapPointEquiv .p12 .p13 (integralOverlap.map modTwo) ∧
    integralOverlap.val.val .p14 ≠ 0 ∧
    (integralOverlap.map modTwo).val.val .p14 = 0 := by
  refine ⟨overlapPointEquiv_natural _ _ _ _, by decide, ?_⟩
  change (2 : ZMod 2) = 0
  exact ZMod.natCast_self 2

end Examples.MatroidChartOverlap
