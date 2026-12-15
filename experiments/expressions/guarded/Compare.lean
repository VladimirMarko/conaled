import AuthorFile_Cross
import AuthorFile_Rapid
import Installed
import ChangedCheck
import Plain

/-! Compare both authored equations and both uses of a solved reference. -/
set_option autoImplicit false
set_option warningAsError true

namespace CheckedFeedback
open SquareKit.GuardedStreams Feedback Projects
open SquareKit.GuardedStreamCompiler

theorem first :
    P_Cross.user_values = PairCheck.answer ∧ DirectPair.values = PairCheck.answer :=
  ⟨P_Cross.user_exact, DirectPair.exact_values⟩

theorem second :
    P_Rapid.user_values = GrowthCheck.requested ∧ DirectGrowth.values = GrowthCheck.requested :=
  ⟨P_Rapid.user_exact.trans (funext GrowthCheck.project_formula),
    DirectGrowth.exact_values.trans (funext GrowthCheck.formula)⟩

theorem coalgebra (i : Nat) :
    P_Cross.user_values i = (Stream'.corec' P_Twin.user_step P_Twin.user_start).get i ∧
    P_Rapid.user_values i = (Stream'.corec' P_Growth.user_step P_Growth.user_start).get i := by
  refine ⟨(congrFun first.1 i).trans (PairCheck.coordinate i).symm, ?_⟩
  exact (congrFun P_Rapid.user_exact i).trans
    (Progress.at_time P_Growth.user_step P_Growth.user_value P_Growth.user_value
      P_Growth.user_square i).symm

theorem original_equations :
    Cross (0,0) id Nat.succ (lift Prod.fst P_Cross.user_values) (lift Prod.snd P_Cross.user_values) :=
  (projected (0,0) id Nat.succ P_Cross.user_values).mp
    (solves P_Cross.user_body P_Cross.user_checked P_Twin.user_start)

theorem rapid_equations :
    Cross (0,0) Nat.succ (fun x => x * 2 + 1)
      (lift Prod.fst P_Rapid.user_values) (lift Prod.snd P_Rapid.user_values) :=
  (projected (0,0) Nat.succ (fun x => x * 2 + 1) P_Rapid.user_values).mp
    (solves P_Rapid.user_body P_Rapid.user_checked P_Growth.user_start)

theorem forced (u v : Stream Nat) (eq : Cross (0,0) Nat.succ (fun x => x * 2 + 1) u v) :
    (u,v) = (lift Prod.fst P_Rapid.user_values, lift Prod.snd P_Rapid.user_values) :=
  (cross_unique (0,0) Nat.succ (fun x => x * 2 + 1)).unique eq rapid_equations

def running (s : Stream (Nat × Nat)) (n : Nat) :=
  ((List.range n).map (fun i => (s i).1 + (s i).2)).sum

theorem causal_total : Causal (lift PairCheck.total) := causal _

theorem original_use :
    P_Cross.user_sums = running PairCheck.answer ∧
    DirectPair.sums = running PairCheck.answer := by
  constructor
  · exact P_Cross.user_sumLaw.trans (congrArg running first.1)
  · exact DirectPair.sum_law.trans (congrArg running first.2)

theorem changed_use :
    P_Rapid.user_sums = running GrowthCheck.requested ∧
    DirectGrowth.sums = running GrowthCheck.requested := by
  constructor
  · exact P_Rapid.user_sumLaw.trans (congrArg running second.1)
  · exact DirectGrowth.sum_law.trans (congrArg running second.2)

theorem stale_reference : P_Cross.user_sums 2 ≠ P_Rapid.user_sums 2 := by
  rw [original_use.1, changed_use.1]
  change 1 ≠ (2 : Nat)
  decide

end CheckedFeedback
