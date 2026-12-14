import Early

namespace HistoryBlocks
open Branches HistoryCompiler

/-- Two observations of the same older slot are correlated. Each
syntactic path to a success requires the observations to disagree. -/
def conflict : P 3 :=
  .branch 2 (.branch 2 .fail (.pure true)) (.branch 2 (.pure true) .fail)

def impossible (d : Nat) : P 2 := .seq (mixed d) conflict

theorem conflict_empty (v : Fin 3 → Bool) : run full conflict v = [] := by
  cases h : v 2 <;> simp [conflict, run, h]

theorem impossible_empty (d : Nat) (v : Fin 2 → Bool) :
    run full (impossible d) v = [] := by
  rw [impossible, run]
  simp [joinRuns, conflict_empty]

theorem early_mixed (d n : Nat) : early (mixed d (n := n)) = mixed d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [mixed, early, ih]
    cases d <;> rfl

theorem unchanged (d : Nat) : early (optimize (impossible d)) = impossible d := by
  unfold optimize impossible
  rw [prune]
  change early (Slice.follow (prune (mixed d) .all) _).code = _
  rw [mixed_all]
  change bindEarly (early (mixed d)) (early conflict) = _
  rw [early_mixed]
  rfl

/-- The outer loop still receives an exponentially long prefix. -/
theorem missed (d : Nat) (v : Fin 2 → Bool) :
    ∃ p : P 2, early (optimize (impossible d)) = .seq p conflict ∧
      (invoke full .remember p v).1.1.length = 2^d ∧
      (invoke full .remember (impossible d) v).1.1 = [] := by
  refine ⟨mixed d, unchanged d, ?_, ?_⟩
  · rw [invoked, mixed_length]
  · rw [invoked, impossible_empty]

end HistoryBlocks
