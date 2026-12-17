import Applications.Matroid.ErasureChoice
import Examples.MatroidComputedDual

/-! # Witnesses for known erasure recovery and safe label selection -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidErasure
open Applications.Matroid ColumnReduction Erasure FieldPlucker MatroidComputedDual

/-- Inspect zero, one or two returned witnesses in label order. -/
def words {n : ℕ} {k : Type*} : Result (Fin n → k) → List (Array k)
  | .impossible => []
  | .unique x => [Array.ofFn x]
  | .ambiguous x z => [Array.ofFn x,Array.ofFn z]

def checkBit := readDual (Equiv.refl _) parity

theorem repeated_id :
    words (decode [2,2] ![1,0,0] (Equiv.refl _) checkBit) = [#[1,0,1]] := by decide +kernel

theorem inconsistent :
    words (decode [] ![1,0,0] (Equiv.refl _) checkBit) = [] := by decide +kernel

theorem intact :
    words (decode [] ![1,1,0] (Equiv.refl _) checkBit) = [#[1,1,0]] := by decide +kernel

theorem full_erasure :
    words (decode [0,1,2] ![1,1,1] (Equiv.refl _) checkBit) =
      [#[0,0,0],#[1,1,0]] := by decide +kernel

/-- The two witnesses are only part of a four-element fiber. -/
theorem all_four :
    Nat.card (completions (rowSpace generator) [0,1,2] ![1,1,1]) = 4 := by
  rw [← computedDual_check (Equiv.refl _) generator [0,1,2] (by decide +kernel)]
  have h : 0 ∈ completions (dependencySpace checkBit) [0,1,2] ![1,1,1] :=
    ⟨Submodule.zero_mem _,fun e he ↦ False.elim (he ((by decide +kernel : ∀ i : Fin 3,
      i ∈ [0,1,2]) e))⟩
  change Nat.card (completions (dependencySpace checkBit) [0,1,2] ![1,1,1]) = 4
  rw [card_completions _ _ (Equiv.refl _) _ h,Nat.card_eq_fintype_card,ZMod.card]
  decide +kernel

/-- Two equal check rows and a zero column. -/
def redundant : Fin 3 → Fin 2 → ℚ := ![![2,2],![1,1],![0,0]]

theorem signed_recovery :
    words (decode [0] ![9,3,4] (Equiv.refl _) redundant) = [#[-3/2,3,4]] := by decide +kernel

theorem inconsistent_with_erasure :
    words (decode [2] ![0,1,9] (Equiv.refl _) redundant) = [] := by decide +kernel

theorem zero_check :
    words (decode [2] ![1,-2,9] (Equiv.refl _) redundant) =
      [#[1,-2,0],#[1,-2,1]] := by decide +kernel

theorem best_safe :
    maximumIndependent checkBit ![3,5,5] [2,1,0] = [2] := by
  rw [maximumIndependent,minimumBasis,completeBasis,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

theorem skip_loss :
    maximumIndependent generator ![-2,4,-1] [0,1,2] = [1] := by
  rw [maximumIndependent,minimumBasis,completeBasis,Applications.Sorting.sortOn_eq_insertionOn]
  decide +kernel

end Examples.MatroidErasure
