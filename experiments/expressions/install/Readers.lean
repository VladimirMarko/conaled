import Proofs
import Receipts
import Applications.FRP.Idle

/-! A separately checked client changes the observations on one fixed pair of images. -/
set_option autoImplicit false
set_option warningAsError true
namespace InstalledPull
open StreamBlocks.Pull.JointPull

theorem replace_values (ns : List Nat) : rich.read ns = compact.read ns :=
  (rich_correct ns).trans (compact_correct ns).symm

theorem replace_checkpoint : rich.checkpoint ≠ compact.checkpoint := by
  change (bill .full).state ≠ (bill .reduced).state
  rw [full_bill, reduced_bill]
  decide

theorem budget :
    rich.instructions = 105 ∧ compact.instructions = 91 ∧
    ¬ ∃ e : Engine, (e = rich ∨ e = compact) ∧
      e.checkpoint = rich.checkpoint ∧ e.instructions ≤ 91 := by
  have cost : rich.instructions = 105 := congrArg Receipt.cost full_bill
  refine ⟨cost, congrArg Receipt.cost reduced_bill, ?_⟩
  rintro ⟨e, rfl | rfl, eq, le⟩
  · omega
  · exact replace_checkpoint eq.symm

open FRPSpec.Frontier.Trace

/-- Each left schedule action here grants a pull of the whole engine.
This schedule is external to the two internal counters. -/
def poll (e : Engine) (a : Schedule) (m : Nat) :=
  e.read [count a .left m]

theorem pause (e : Engine) (a : Schedule) (k m : Nat) :
    poll e (idle k a) m = poll e a (m-k) := by
  simp only [poll,count_idle]

theorem later (a : Schedule) (k m : Nat) :
    poll compact (idle k a) (m+k) = poll rich a m := by
  rw [pause, Nat.add_sub_cancel]
  exact (replace_values _).symm

open Examples.ExecutionChoices OracleComputation Plan Examples.ObservationRequirements Receipts

/-- Feed the delivered length to a checkpoint consumer twice. -/
def sizeAt (e : Engine) (ns : List Nat) := (e.read ns).length

theorem client (ns : List Nat) :
    let n := sizeAt rich ns
    let m := sizeAt compact ns
    Refines twice (fun _ v => v) (order n n) (valueTwice m) ∧
    ¬ Refines twice (fun t _ => t) (order n n) (valueTwice m) := by
  dsimp only [sizeAt]
  rw [replace_values]
  exact ⟨(sharing _).2.1,(sharing _).2.2.2⟩

private theorem cuts : rich.read [6,0,1,7] = [(0,0),(2,3),(4,6)] := by
  rw [rich_correct]
  rfl

private theorem view_change :
    sizeAt compact [6,0,1,7] = 3 ∧
    poll compact (idle 1 (fun _ => some .left)) 2 ≠ poll rich (fun _ => some .left) 2 := by
  constructor
  · unfold sizeAt
    rw [← replace_values, cuts]
    rfl
  · rw [pause]
    unfold poll
    rw [← replace_values, rich_correct, rich_correct]
    intro h
    contradiction

end InstalledPull
