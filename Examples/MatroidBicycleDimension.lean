import Applications.Matroid.BicycleDimension
import Examples.MatroidBicycle

/-! # Minimum constraints for odd basis counts -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidBicycleDimension
open Applications.Matroid Binary FieldPlucker Set Module MatroidFieldDuality
open scoped Matroid

theorem zero_dimension :
    IsLeast {n | ∃ S, S.ncard = n ∧ Odd (avoidingCount MatroidBicycle.system.native S)} 0 := by
  have h := native_even MatroidBicycle.system
  have hg := MatroidBicycle.system.native_ground
  have he := (bicycleSpace_eq_bot_iff_odd hg h).mpr MatroidBicycle.triangle_odd
  have ht := least_odd_avoidingCount hg h
  rwa [he,finrank_bot] at ht

theorem one_dimension :
    IsLeast {n | ∃ S, S.ncard = n ∧ Odd (containingCount line.native S)} 1 := by
  have h := least_odd_containingCount line.native_ground (native_even line)
  rwa [MatroidBicycle.line_bicycle.1,rowSpace_finrank copies spanning] at h

/-- Deletion can introduce a smaller basis even though no original basis survives. -/
theorem rank_drop :
    avoidingCount line.native univ = 0 ∧
      Nat.card {B // (line.native ↾ (line.native.E \ univ)).IsBase B} = 1 := by
  constructor
  · have hi : IsEmpty {B // line.native.IsBase B ∧ Disjoint B univ} := by
      constructor
      rintro ⟨B,hb,hd⟩
      have hn : (maximalMinors copies spanning).IsBase B := hb
      have he : B = ∅ := by simpa only [disjoint_iff_inter_eq_empty,inter_univ] using hd
      have hc := hn.ncard
      simp [he] at hc
    exact Nat.card_of_isEmpty
  obtain ⟨B,hb⟩ := (line.native ↾ (line.native.E \ univ)).exists_isBase
  have he (C) (hc : (line.native ↾ (line.native.E \ univ)).IsBase C) : C = ∅ := by
    simpa using hc.subset_ground
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨B,hb⟩,fun C ↦
    Subtype.ext ((he _ C.property).trans (he B hb).symm)⟩

def pairs : Fin 4 → Fin 2 → ZMod 2 := ![![1,0],![1,0],![0,1],![0,1]]

theorem full : ∃ f, minor pairs f ≠ 0 := by
  refine ⟨![0,2],?_⟩
  change (Matrix.of (fun i j : Fin 2 ↦ pairs (![0,2] i) j)).det ≠ 0
  rw [Matrix.det_fin_two]
  decide

def parallelPairs : StrongCoefficientMatroid (ZMod 2) (Fin 4) 2 :=
  StrongCoefficientMatroid.mk (maximalMinors pairs full) (maximalMinors_strong pairs full)

theorem two_dimension : finrank (ZMod 2) (bicycleSpace parallelPairs.native) = 2 := by
  rw [bicycleSpace,circuitSpan_native_dual,circuitSpan_native,parallelPairs,toSubspace_mk,
    coordinateSubspace_minors,RankSubspace.dual_rowSubspace]
  change finrank (ZMod 2) (↥(dependencySpace pairs ⊓ rowSpace pairs)) = 2
  rw [inf_eq_right.mpr _,rowSpace_finrank pairs full]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,mem_dependencySpace]
  intro j
  fin_cases i <;> fin_cases j <;> simp [pairs,Fin.sum_univ_succ] <;> decide

theorem different_pairs : Odd (avoidingCount parallelPairs.native {0,2}) := by
  rw [parallelPairs]
  change Odd (avoidingCount (columnMatroid pairs full) _)
  rw [odd_avoidingCount_iff,← det_maskedGram_ne_zero_iff pairs _ full,Matrix.det_fin_two]
  simp [maskedGram,Matrix.mul_apply,Fin.sum_univ_succ,pairs]

theorem same_pair : ¬ Odd (avoidingCount parallelPairs.native {0,1}) := by
  rw [parallelPairs]
  change ¬ Odd (avoidingCount (columnMatroid pairs full) _)
  rw [odd_avoidingCount_iff,← det_maskedGram_ne_zero_iff pairs _ full,Matrix.det_fin_two]
  simp [maskedGram,Matrix.mul_apply,Fin.sum_univ_succ,pairs]

theorem forced_pair_test :
    Odd (containingCount parallelPairs.native {0,2}) ∧ ¬ Odd (containingCount parallelPairs.native {0,1}) := by
  have h (S : Set (Fin 4)) (hs : S.ncard = 2) :
      Odd (containingCount parallelPairs.native S) ↔ Odd (avoidingCount parallelPairs.native S) := by
    rw [← two_dimension] at hs
    rw [odd_containingCount_iff_bijective parallelPairs.native_ground (native_even parallelPairs) hs,
      odd_avoidingCount_iff_bijective parallelPairs.native_ground (native_even parallelPairs) hs]
  exact ⟨(h _ (ncard_pair (by decide))).mpr different_pairs,
    fun ho ↦ same_pair ((h _ (ncard_pair (by decide))).mp ho)⟩

end Examples.MatroidBicycleDimension
