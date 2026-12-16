import AuthorFile_Exposure
import Installed
import ChangedCheck

namespace SelectedEvidence
open Projects P_Running P_Thin P_Exposure

theorem step (s : Nat → Nat) (n : Nat) :
    user_running s 0 = 0 ∧ user_running s (n+1) = user_running s n + s n := by
  rw [user_backlog]
  refine ⟨rfl, ?_⟩
  unfold user_prior
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

def prior (s : Nat → Nat) (n : Nat) := ((List.range n).map s).sum

def oracle (s : Nat → Nat × Nat) := fun i => (s i).1

theorem slow :
    user_slowB = prior (oracle PairCheck.answer) ∧
    user_slowE = prior (prior (oracle PairCheck.answer)) := by
  have h : user_slowX = oracle PairCheck.answer := congrArg oracle P_Cross.user_exact
  exact ⟨(user_backlog _).trans (congrArg prior h),
    user_slow.trans (congrArg (fun s => prior (prior s)) h)⟩

theorem fast :
    user_fastB = prior (oracle GrowthCheck.requested) ∧
    user_fastE = prior (prior (oracle GrowthCheck.requested)) := by
  have h : user_fastX = oracle GrowthCheck.requested :=
    congrArg oracle (P_Rapid.user_exact.trans (funext GrowthCheck.project_formula))
  exact ⟨(user_backlog _).trans (congrArg prior h),
    user_fast.trans (congrArg (fun s => prior (prior s)) h)⟩

theorem controls :
    (user_slowB 0, user_slowE 0, user_fastB 0, user_fastE 0) = (0,0,0,0) ∧
    (user_slowB 3, user_slowE 3, user_fastB 3, user_fastE 3) = (1,0,3,1) ∧
    user_slowE 3 ≠ prior (fun i => user_slowB (i+1)) 3 ∧
    user_fastE 3 ≠ prior (fun i => user_fastB (i+1)) 3 := by
  rw [slow.1, slow.2, fast.1, fast.2]
  decide

#print axioms step
#print axioms controls
end SelectedEvidence
