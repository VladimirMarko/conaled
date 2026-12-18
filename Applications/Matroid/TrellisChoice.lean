import Applications.Matroid.TrellisPeak
import Applications.Matroid.TrellisCandidates

/-! # Deciding compatibility of peak and total optima -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open SyndromeDecoder FieldPlucker FieldPlucker.CodeTrellis SubsetOrder
variable {E : Type*} [DecidableEq E] {n r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → Bit)

/-- Evaluate a proposed order without building the subset table. -/
def evaluate (o : Objective) (xs : List E) : ℕ :=
  let all := (List.finRange n).map p.symm
  let rank := (ColumnReduction.orderedBasis v all).length
  score (fun ys t ↦ charge o (measured all v rank ys) t) xs

/-- One more than the work at a known feasible order is a sufficient
penalty for any violation of the optimal peak. -/
def penalty (xs : List E) : ℕ := evaluate p v .tests xs + 1

def constrained : Objective :=
  let a := optimize p v .peak
  .penalized a.value (penalty p v a.order)

def bestAtPeak : Entry E := optimize p v (constrained p v)

variable [Fintype E]

theorem evaluate_eq (o : Objective) (xs : List E) :
    evaluate p v o xs = price (dependencySpace v) o xs := by
  unfold evaluate price
  apply congrArg (fun f ↦ score f xs)
  funext ys t
  unfold cost
  rw [measured_eq v _ (by simp [Equiv.symm_apply_eq])]
  unfold dimension
  rw [← FieldPlucker.rowSpace_orthogonal]
  exact congrArg (fun d ↦ charge o d t) (finrank_codeState_dual _ _).symm

local notation "C" => dependencySpace v
local notation "w" => Entry.value (optimize p v Objective.peak)
local notation "chosen" => permutation p v (constrained p v)

theorem constrained_peak : orderWidth chosen C = w := by
  rw [← peak_eq]
  apply le_antisymm _ (minimum p v .peak _)
  apply below_penalty C _ (p := penalty p v (optimize p v .peak).order)
  change price C (constrained p v) _ < _
  rw [← attained]
  refine (minimum p v (constrained p v) (permutation p v .peak)).trans_lt ?_
  rw [permutation_order]
  have hw : price C .peak (optimize p v .peak).order ≤ w :=
    (optimal p v .peak).exact_value.symm.le
  unfold constrained
  rw [no_penalty C _ hw,penalty,evaluate_eq]
  exact Nat.lt_succ_self _

variable (fee : E → Bit → ℤ)

theorem constrained_tests : tests p v fee (List.ofFn chosen) = (bestAtPeak p v).value := by
  have hw := constrained_peak p v
  rw [← peak_eq] at hw
  rw [tests_eq,bestAtPeak,attained]
  exact (no_penalty C _ hw.le _).symm

theorem constrained_minimum (e : Fin n ≃ E) (he : orderWidth e C = w) :
    (bestAtPeak p v).value ≤ tests p v fee (List.ofFn e) := by
  rw [tests_eq]
  rw [← peak_eq] at he
  exact (minimum p v (constrained p v) e).trans_eq (no_penalty C _ he.le _)

/-- The observed gap characterizes impossibility of a common minimizing order. -/
theorem incompatible :
    (optimize p v .tests).value < (bestAtPeak p v).value ↔
      ¬ ∃ e : Fin n ≃ E, orderWidth e C = w ∧
        tests p v fee (List.ofFn e) = (optimize p v .tests).value := by
  constructor
  · rintro h ⟨e,he,ht⟩
    exact h.not_ge ((constrained_minimum p v fee e he).trans_eq ht)
  intro h
  have hl := tests_optimal p v fee chosen
  rw [tests_attained,constrained_tests] at hl
  exact lt_of_le_of_ne hl fun he ↦ h ⟨chosen,constrained_peak p v,(constrained_tests p v fee).trans he.symm⟩

end Applications.Matroid.TrellisOrder
