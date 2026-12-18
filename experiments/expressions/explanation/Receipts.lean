import Examples.JointChoices
import Examples.ObservationRequirements

/-! Two size requests with a required checkpoint before projection. -/
set_option autoImplicit false
set_option warningAsError true
namespace Receipts
open Examples.JointChoices Examples.ExecutionChoices Examples.ObservationRequirements
open OracleComputation Plan

/-- At this boundary the consumer asks for the *encoded* intermediate. -/
theorem only_saved (z : Choice) (n : Nat) (h : accepts 5 1 (some .project) z = true) :
    z = saved ∧ size z = 5 ∧ callsFor z = 1 ∧
    eval twice (source z.val.1) n = Part.some (Nat.pair (n+2) (n+1)) ∧
    eval twice (code z) n = Part.some (n+2) ∧ Uses twice (code z) n (n+2) 1 := by
  have eq : z = saved := by
    apply pinned_unique
    simp only [accepts, Bool.and_eq_true] at h
    have hp : some Reader.project = some z.val.2 := by simpa using h.2
    exact (Option.some.inj hp).symm
  subst z
  exact ⟨rfl,rfl,rfl,(linked saved n).1,(linked saved n).2,usage saved n⟩

def checkpointPlan (n : Nat) : Plan :=
  .ask n fun a => .done (Nat.pair a (n+1)).unpair.1

theorem expansion : Expands (code saved) checkpointPlan :=
  .comp .left (.pair .query .succ)

/-- The encoded checkpoint is projected before the client sees a value. -/
theorem exposed (n : Nat) : checkpointPlan n = readAt n := by
  simp [checkpointPlan,readAt]

def valueTwice (n : Nat) := (checkpointPlan n).thenDo fun x => add x x

def twiceLog (n m : Nat) : Log := [(n,n+2),(m,m+2)]

theorem ordered_calls (n m : Nat) :
    Runs twice (order n m) (twiceLog n m) ((n+2)+(m+2)) ∧
    Runs twice (reversed n m) (twiceLog m n) ((n+2)+(m+2)) :=
  ⟨.ask (Part.mem_some _) (.ask (Part.mem_some _) (.done _)),
   .ask (Part.mem_some _) (.ask (Part.mem_some _) (.done _))⟩

theorem reordering (n m : Nat) :
    Refines twice count (order n m) (reversed n m) ∧
    (Refines twice (fun t _ => t) (order n m) (reversed n m) ↔ n = m) := by
  refine ⟨exchange (a := n+2) (b := m+2) (Part.mem_some _) (Part.mem_some _),?_⟩
  rw [(ordered_calls n m).1.compare (ordered_calls n m).2]
  simp [twiceLog]
  grind

theorem sharing (n : Nat) :
    Runs twice (valueTwice n) [(n,n+2)] ((n+2)+(n+2)) ∧
    Refines twice (fun _ v => v) (order n n) (valueTwice n) ∧
    ¬ Refines twice count (order n n) (valueTwice n) ∧
    ¬ Refines twice (fun t _ => t) (order n n) (valueTwice n) := by
  unfold valueTwice order
  rw [exposed]
  have h : n+2 ∈ twice n := Part.mem_some _
  refine ⟨.ask h (.done _),?_,no_repeat h,?_⟩
  · rw [(read_run h).repeat_iff add (.done _)]
  · rw [(read_run h).repeat_iff add (.done _)]
    simp

theorem missing (n : Nat) :
    ¬Refines (fun _ => Part.none) (fun _ v => v) (demand n) (eager n) :=
  stuck

private theorem direct_loses :
    accepts 5 1 (some .project) remote = false ∧
    accepts 5 1 (some .project) Examples.JointChoices.direct = false ∧
    accepts 5 1 (some .project) saved = true := by decide

private theorem receipt : Uses twice (code saved) 2 4 1 :=
  (only_saved saved 2 direct_loses.2.2).2.2.2.2.2

private theorem read_boundary (n : Nat) :
    Plan.result twice (readAt n) = eval twice (code saved) n :=
  (congrArg (Plan.result twice) (exposed n).symm).trans (expansion.adequate twice n)

end Receipts
