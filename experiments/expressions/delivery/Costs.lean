import ProgressChecks
import Accounting

/-! Compare identical absolute prefix requests, retaining only the service state. -/
set_option autoImplicit false
set_option warningAsError true

namespace Delivered
open Feedback Feedback.Accounting Projects

abbrev Pair := Nat × Nat

def retainedRun (ns : List Nat) : Counted (List (List Pair) × List Pair) :=
  load P_Rapid.user_body P_Growth.user_start ns

def freshRun (ns : List Nat) : Counted (List (List Pair) × Unit) :=
  serve (restart [] (fresh P_Rapid.user_body P_Growth.user_start)) ns ()

def directRun (ns : List Nat) : Counted (List (List Pair) × Unit) :=
  serve (restart P_Growth.user_start (compact P_Growth.user_step)) ns ()

theorem retained_exact (ns : List Nat) :
    (retainedRun ns).1 =
      (ns.map P_Grow.entry_grow.execute, (List.range (ns.foldl max 0)).map GrowthCheck.requested) :=
  saved _ P_Rapid.user_checked _ _ CheckedFeedback.second.1 ns

theorem fresh_exact (ns : List Nat) :
    (freshRun ns).1 = (ns.map P_Grow.entry_grow.execute, ()) := by
  have h : (fun n => (fresh P_Rapid.user_body P_Growth.user_start n []).1) =
      P_Grow.entry_grow.execute := funext fun n => fresh_value _ _ n []
  exact (repeated [] (fresh P_Rapid.user_body P_Growth.user_start) ns).trans
    (congrArg (fun f => (ns.map f, ())) h)

theorem direct_exact (ns : List Nat) :
    (directRun ns).1 = (ns.map P_Grow.entry_grow.execute, ()) := by
  have h : (fun n => (compact P_Growth.user_step n P_Growth.user_start).1) =
      P_Grow.entry_grow.execute := by
    funext n
    exact (compact_value _ n _).trans
      ((GrowthCheck.installed n).1.trans (changed n).1.symm)
  exact (repeated P_Growth.user_start (compact P_Growth.user_step) ns).trans
    (congrArg (fun f => (ns.map f, ())) h)

theorem live (ns : List Nat) : (retainedRun ns).1.2.length = ns.foldl max 0 := by
  rw [retained_exact, List.length_map, List.length_range]

theorem initial_cost : (tick P_Rapid.user_body P_Growth.user_start []).2 = (0,1,1,0,1) := rfl

theorem further_cost (x : P_Growth.user_State) (xs : List P_Growth.user_State) :
    let n := xs.length + 1
    (tick P_Rapid.user_body P_Growth.user_start (x::xs)).2 = (0,3,1,3*n,n+1) := by
  simp [tick, size, Resources.bind, visit, price, P_Rapid.user_body, Prod.mk_add_mk]
  omega
end Delivered
