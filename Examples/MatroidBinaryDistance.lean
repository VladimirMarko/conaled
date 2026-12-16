import Applications.Matroid.BinaryDistance
import Examples.MatroidBicycleDimension

/-! # Repairs involving both insertion and removal -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidBinaryDistance
open Applications.Matroid Binary FieldPlucker MatroidBicycleDimension Set Module
open scoped symmDiff Matroid

/-- Forbidding a whole parallel class loses one rank. The surviving
parallel class contributes another radical dimension. -/
theorem lost_pair :
    finrank (ZMod 2) (maskedRadical (circuitSpan parallelPairs.native✶) {0,1}) = 2 := by
  rw [circuitSpan_native_dual,parallelPairs,toSubspace_mk,coordinateSubspace_minors]
  have he : maskedRadical (rowSpace pairs) {0,1} = rowSpace pairs := by
    refine le_antisymm (fun _ hx ↦ hx.1) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    refine ⟨Submodule.subset_span ⟨i,rfl⟩,(mem_dependencySpace_iff_rowSpace pairs _).mp ?_⟩
    rw [mem_dependencySpace]
    intro j
    fin_cases i <;> fin_cases j <;> simp [pairs,Fin.sum_univ_succ]
    decide
  change finrank (ZMod 2) (maskedRadical (rowSpace pairs) {0,1}) = 2
  rw [he,rowSpace_finrank pairs full]

theorem nearest_swap :
    IsLeast {n | ∃ T, (({0,1} : Set (Fin 4)) ∆ T).ncard = n ∧ Odd (avoidingCount parallelPairs.native T)} 2 ∧
    Function.Bijective (readCoordinates (maskedRadical (circuitSpan parallelPairs.native✶) {0,1}) {1,2}) := by
  have hg := parallelPairs.native_ground
  have h := native_even parallelPairs
  have he : ({0,1} : Set (Fin 4)) ∆ {0,2} = {1,2} := by ext i; fin_cases i <;> simp [mem_symmDiff]
  constructor
  · have hd := least_avoiding_distance hg h {0,1}
    rwa [lost_pair] at hd
  rw [← he,bijective_iff_closest_avoiding hg h,he,lost_pair]
  exact ⟨different_pairs,ncard_pair (by decide)⟩

theorem empty_start :
    IsLeast {n | ∃ T, T.ncard = n ∧ Odd (avoidingCount parallelPairs.native T)} 2 := by
  have hg := parallelPairs.native_ground
  have h := native_even parallelPairs
  have hd := least_avoiding_distance hg h ∅
  rw [maskedRadical_empty_eq_bicycle hg h,two_dimension] at hd
  simpa only [show ∀ T : Set (Fin 4), ∅ ∆ T = T by intro T; ext; grind] using hd

/-- Over F₃ the constant vector survives a swap of ignored coordinates.
The two changed products are both one, so only their difference vanishes. -/
theorem ternary_swap :
    let W := rowSpace (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ZMod 3))
    let p : Fin 4 → ZMod 3 := fun _ ↦ 1
    p ∈ maskedRadical W {0} ∧ p ∈ maskedRadical W {1} ∧ p 0 * p 0 + p 1 * p 1 ≠ 0 := by
  intro W p
  have hp : p ∈ W := Submodule.subset_span ⟨0,rfl⟩
  refine ⟨⟨hp,?_⟩,⟨hp,?_⟩,by decide⟩ <;>
    refine (mem_dependencySpace_iff_rowSpace (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ZMod 3)) _).mp ?_ <;>
    rw [mem_dependencySpace] <;> intro i <;> simp [Fin.sum_univ_succ,p] <;> decide

end Examples.MatroidBinaryDistance
