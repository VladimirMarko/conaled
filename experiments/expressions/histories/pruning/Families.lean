import PruneSize

namespace HistoryBlocks
open Branches HistoryCompiler

theorem mixed_length (d : Nat) (v : Fin n → Bool) :
    (run full (mixed d) v).length = 2^d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [mixed, run, Nat.pow_succ]
    change ((run full (mixed d) (extend v false)).map _ ++
      ((run full (mixed d) (extend v true)).map _ ++ [])).length = _
    simp only [List.length_append, List.length_map, ih, List.length_nil]
    omega

theorem mixed_demand (d n : Nat) :
    prune (mixed d (n := n)) ⟨true,false⟩ = Slice.drop := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [mixed, prune, ih]
    rfl

theorem mixed_all (d n : Nat) :
    prune (mixed d (n := n)) .all = ⟨mixed d,.all⟩ := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [mixed, prune, ih]
    rfl

theorem rejected_code (d : Nat) : optimize (rejected d) = .fail := rfl

def sparse (d : Nat) : P 2 :=
  .seq (.alt (mixed d) (.pure false)) (.branch 0 (.emit false) .fail)

theorem sparse_code (d : Nat) : optimize (sparse d) =
    .seq (.pure false) (.branch 0 (.emit false) .fail) := by
  unfold optimize sparse
  rw [prune, prune]
  simp only [Slice.follow, Slice.combine]
  erw [mixed_demand]
  rfl

def gated (d : Nat) : P 2 :=
  .seq (.alt (mixed d) (.read 0)) (.branch 0 (.branch 2 .fail (.emit false)) .fail)

theorem gated_code (d : Nat) : optimize (gated d) =
    .seq (.branch 0 (.pure false) .fail) (.branch 0 (.branch 2 .fail (.emit false)) .fail) := by
  unfold optimize gated
  rw [prune, prune]
  simp only [Slice.follow, Slice.combine]
  erw [mixed_demand]
  rfl

def delayed (d : Nat) : P 2 := .seq (mixed d) (.branch 2 .fail (.emit false))

theorem delayed_code (d : Nat) : optimize (delayed d) = delayed d := by
  unfold optimize delayed
  rw [prune]
  change (Slice.follow (prune (mixed d) .all) _).code = _
  rw [mixed_all]
  rfl

end HistoryBlocks
