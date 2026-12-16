import AuthorFile_DirectProof
import Installed
import ChangedCheck

namespace ExplicitOracle
open Projects Projects.P_DirectThin
open Projects.P_DirectProof

def b (s : Nat → Nat × Nat) (n : Nat) :=
  ((List.range n).map fun i => (s i).1).sum

def e (s : Nat → Nat × Nat) (n : Nat) :=
  ((List.range n).map (b s)).sum

theorem slow : user_backlog = b PairCheck.answer ∧ user_exposure = e PairCheck.answer :=
  ⟨(Feedback.accumulated user_x 0).trans (congrArg b P_Cross.user_exact),
    user_exact.trans (congrArg e P_Cross.user_exact)⟩

theorem fast : user_rapidBacklog = b GrowthCheck.requested ∧
    user_rapidExposure = e GrowthCheck.requested := by
  have h := P_Rapid.user_exact.trans (funext GrowthCheck.project_formula)
  exact ⟨(Feedback.accumulated user_y 0).trans (congrArg b h),
    user_rapidExact.trans (congrArg e h)⟩

theorem start : (user_backlog 0, user_exposure 0, user_rapidBacklog 0, user_rapidExposure 0) =
    (0, 0, 0, 0) := by
  rw [slow.1, slow.2, fast.1, fast.2]
  rfl

def early (s : Nat → Nat × Nat) :=
  ((List.range 4).map fun i => b s (i+1)).sum

theorem fourth :
    (user_exposure 4, early PairCheck.answer, user_rapidExposure 4, early GrowthCheck.requested) =
    (1, 3, 4, 11) := by
  rw [slow.2, fast.2]
  decide
end ExplicitOracle
