import Applications.Matroid.BinaryWithdrawal
import Examples.MatroidMinorDistance

/-! # Shortest repairs with different numbers of withdrawals -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidWithdrawal
open Applications.Matroid Binary FieldPlucker MatroidBicycleDimension MatroidMinorDistance Set
open scoped Matroid symmDiff

theorem mixed_choices :
    Function.Bijective (readCoordinates (circuitSpan (parallelPairs.native✶ ↾ {0,1})) {1}) ∧
      (bicycleMatroid (parallelPairs.native ＼ {0,1})).IsBase {2} := by
  have he := closest_avoiding_min_withdrawal_iff parallelPairs.native_ground
    (native_even parallelPairs) {0,1} {0,2}
  have ha : ({0,1} : Set (Fin 4)) \ {0,2} = {1} := by ext i; fin_cases i <;> simp
  have hc : ({0,2} : Set (Fin 4)) \ {0,1} = {2} := by ext i; fin_cases i <;> simp
  rw [mixed.1,mixed.2,Set.symmDiff_def,ha,hc] at he
  apply he.mp
  exact ⟨⟨different_pairs,ncard_pair (by decide)⟩,ncard_singleton _⟩

theorem mixed_minima :
    IsLeast {n | ∃ T, (({0,1} : Set (Fin 4)) \ T).ncard = n ∧ Odd (avoidingCount parallelPairs.native T)} 1 ∧
    ∃ T, (Odd (avoidingCount parallelPairs.native T) ∧ (({0,1} : Set (Fin 4)) ∆ T).ncard = 2) ∧
      (({0,1} : Set (Fin 4)) \ T).ncard = 1 := by
  have hg := parallelPairs.native_ground
  have h := native_even parallelPairs
  have hl := least_avoiding_withdrawal hg h {0,1}
  have he := exists_closest_avoiding_min_withdrawal hg h {0,1}
  rw [mixed.1] at hl
  rw [mixed.1,mixed.2] at he
  exact ⟨hl,he⟩

def copies : Fin 3 → Fin 1 → ZMod 2 := fun _ _ ↦ 1

theorem spanning : ∃ f, minor copies f ≠ 0 := by
  refine ⟨![0],?_⟩
  change (Matrix.of (fun i j : Fin 1 ↦ copies (![0] i) j)).det ≠ 0
  rw [Matrix.det_fin_one]
  decide

def triple : StrongCoefficientMatroid (ZMod 2) (Fin 3) 1 :=
  StrongCoefficientMatroid.mk (maximalMinors copies spanning) (maximalMinors_strong copies spanning)

theorem triple_counts :
    Odd (avoidingCount triple.native ∅) ∧ ¬ Odd (avoidingCount triple.native {0}) ∧
      Odd (avoidingCount triple.native {0,1}) := by
  change Odd (avoidingCount (columnMatroid copies spanning) ∅) ∧
    ¬ Odd (avoidingCount (columnMatroid copies spanning) {0}) ∧
    Odd (avoidingCount (columnMatroid copies spanning) {0,1})
  simp_rw [odd_avoidingCount_iff,← det_maskedGram_ne_zero_iff copies _ spanning,Matrix.det_fin_one]
  simp [maskedGram,Matrix.mul_apply,copies,Fin.sum_univ_succ]
  decide

/-- Forbid one of three parallel elements. Both removing it and adding
another are shortest, but only the latter withdraws nothing. -/
theorem unequal_withdrawals :
    IsLeast {n | ∃ T, (({0} : Set (Fin 3)) ∆ T).ncard = n ∧ Odd (avoidingCount triple.native T)} 1 ∧
    (({0} : Set (Fin 3)) ∆ ∅).ncard = 1 ∧ Odd (avoidingCount triple.native ∅) ∧
    (({0} : Set (Fin 3)) ∆ {0,1}).ncard = 1 ∧ Odd (avoidingCount triple.native {0,1}) ∧
    (({0} : Set (Fin 3)) \ {0,1}).ncard < (({0} : Set (Fin 3)) \ ∅).ncard := by
  have hd : ({0} : Set (Fin 3)) ∆ ∅ = {0} := by ext; grind
  have he : ({0} : Set (Fin 3)) ∆ {0,1} = {1} := by ext i; fin_cases i <;> simp [mem_symmDiff]
  rw [hd,he,ncard_singleton,ncard_singleton]
  refine ⟨⟨⟨∅,by rw [hd,ncard_singleton],triple_counts.1⟩,?_⟩,
    rfl,triple_counts.1,rfl,triple_counts.2.2,by simp⟩
  rintro _ ⟨T,rfl,ht⟩
  apply Nat.one_le_iff_ne_zero.mpr
  intro hz
  rw [ncard_eq_zero,Set.symmDiff_eq_empty] at hz
  exact triple_counts.2.1 (hz.symm ▸ ht)

theorem required_pair :
    let M := MatroidFieldDuality.line.native
    IsLeast {n | ∃ T, ((univ : Set Bool) \ T).ncard = n ∧ Odd (containingCount M T)} 1 ∧
    ∃ T, Odd (containingCount M T) ∧ ((univ : Set Bool) ∆ T).ncard = 1 ∧
      Function.Bijective (readCoordinates (circuitSpan (M ↾ univ)) (univ \ T)) ∧
      (bicycleMatroid (M ／ univ)).IsBase (T \ univ) := by
  intro M
  have hg := MatroidFieldDuality.line.native_ground
  have h := native_even MatroidFieldDuality.line
  have hl := least_containing_withdrawal hg h univ
  rw [pure_nullity.1] at hl
  obtain ⟨T,ht⟩ := exists_closest_containing_min_withdrawal hg h univ
  have he := (closest_containing_min_withdrawal_iff hg h univ T).mp ht
  rw [pure_nullity.1,pure_nullity.2.1,finrank_bot,add_zero] at ht
  exact ⟨hl,T,ht.1.1,ht.1.2,he⟩

end Examples.MatroidWithdrawal
