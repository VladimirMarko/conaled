import AuthorFile_SharedProof
open Projects.P_SharedProof Projects.P_SharedThin

theorem shared_steps (s : Nat → Nat) (n : Nat) :
    user_backlog s 0 = 0 ∧ user_exposure s 0 = 0 ∧
    user_backlog s (n + 1) = user_backlog s n + s n ∧
    user_exposure s (n + 1) = user_exposure s n + user_backlog s n := by
  rw [user_once, user_twice]
  simp [user_prefix, List.range_succ, List.sum_append]
#print axioms shared_steps
