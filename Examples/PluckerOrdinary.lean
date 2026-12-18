import Applications.Geometry.PluckerOrdinaryLine
import Mathlib.Data.ZMod.Basic

/-! A nilpotent test and two disjoint local frames. -/
set_option autoImplicit false
noncomputable section
open Applications.Matroid Applications.Matroid.PluckerCharts
open Ordinary Coefficients

namespace Examples.PluckerOrdinary

def tuple : Coordinate → ZMod 4
  | .p13 => 3
  | .p14 => 2
  | _ => 1

def point : Chart .p12 (ZMod 4) :=
  ⟨tuple, rfl, (IntegralChart.null_quadric_iff tuple).mpr (by decide)⟩

lemma pivot : IsUnit (point.val .p13) :=
  ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

def evaluate : Extended .p12 .p13 →+* ZMod 4 :=
  UniversalRing.lift ((overlapHomEquiv .p12 .p13).symm ⟨point, pivot⟩)

lemma value (i : Coordinate) : evaluate (overlapSection .p12 .p13 i) = tuple i := by
  rw [evaluate, overlapSection, UniversalRing.lift_unit]
  exact overlapHomEquiv_symm_coordinate (B := ZMod 4) .p12 .p13 ⟨point, pivot⟩ i

/-- The old pivot becomes 3. The nonzero square-zero coordinate survives. -/
theorem change :
    evaluate (changePivot .p12 .p13 (overlapSection .p13 .p12 .p12)) = 3 ∧
    evaluate (changePivot .p12 .p13 (overlapSection .p13 .p12 .p14)) = 2 ∧
    (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4)^2 = 0 := by
  have e (i : Coordinate) (x : ZMod 4) (h : tuple i = x * tuple .p13) :
      evaluate (changePivot .p12 .p13 (overlapSection .p13 .p12 i)) = x := by
    apply ((pivotUnit .p12 .p13).map evaluate).mul_right_cancel
    rw [← map_mul, pivot_mul, value, value, h]
  exact ⟨e _ _ (by decide), e _ _ (by decide), by decide, by decide⟩

example : pointMap (IntegralChart.evaluate point) (inChart (j := .p12) le_rfl .p14) = 2 :=
  normalized_point point .p14

example (i : Coordinate) :
    pointMap ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).comp (IntegralChart.evaluate point))
        (inChart (j := .p12) le_rfl i) =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (tuple i) := by
  rw [change_scalars, normalized_point]
  rfl

abbrev Pair := ZMod 4 × ZMod 4

def split : Coordinate → Pair
  | .p12 => (1, 0)
  | .p13 => (0, 1)
  | _ => 0

theorem local_frames :
    IsNull (quadric split) ∧ Ideal.span (Set.range split) = ⊤ ∧ ∀ i, ¬IsUnit (split i) := by
  refine ⟨(IntegralChart.null_quadric_iff _).mpr (by decide), ?_, ?_⟩
  · apply (Ideal.eq_top_iff_one _).mpr
    rw [show (1 : Pair) = split .p12 + split .p13 by decide]
    exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_range_self _))
      (Ideal.subset_span (Set.mem_range_self _))
  · intro i
    cases i <;> simp [split, Prod.isUnit_iff] <;> decide

def left : Chart .p12 (ZMod 4) :=
  ⟨fun i => (split i).1, rfl, (IntegralChart.null_quadric_iff _).mpr (by decide)⟩

def right : Chart .p13 (ZMod 4) :=
  ⟨fun i => (split i).2, rfl, (IntegralChart.null_quadric_iff _).mpr (by decide)⟩

/-- The two factors of the split family really are pullbacks of the six sections. -/
theorem recover_split (i : Coordinate) :
    (pointMap (IntegralChart.evaluate left) (inChart (j := .p12) le_rfl i),
     pointMap (IntegralChart.evaluate right) (inChart (j := .p13) le_rfl i)) = split i := by
  rw [normalized_point, normalized_point]
  rfl

/-- No single section has invertible coefficients in all covering frames. -/
theorem no_single_pivot (i : Coordinate) :
    ¬∀ j, IsUnit (inChart (j := j) le_rfl i) := by
  intro h
  apply local_frames.2.2 i
  rw [← recover_split, Prod.isUnit_iff]
  exact ⟨(h .p12).map (pointMap (IntegralChart.evaluate left)),
    (h .p13).map (pointMap (IntegralChart.evaluate right))⟩

end Examples.PluckerOrdinary
