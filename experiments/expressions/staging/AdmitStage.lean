/-! Replay vocabulary. A prefix count compresses a trace of consecutive
unfolds of the same recursive driver. No target search in this module. -/
set_option autoImplicit false
set_option warningAsError true

namespace Staging

inductive Job where
  | pulls (count : Nat)
  | row
  | opaque
  deriving Repr

inductive Trace where
  | ordinary
  | peel (depth : Nat)
  | materialize
  | duplicate
  deriving DecidableEq, Repr

structure Target where
  lookup : Bool
  growth : Nat
  expansion : Nat

/-- Additional driver nodes or static slots. Each step of trace expansion
emits one node or evaluates one row. -/
def extra : Trace → Nat
  | .peel d => d
  | .materialize => 8
  | _ => 0

def allowed (j : Job) (t : Target) (r : Trace) : Bool :=
  extra r ≤ t.growth && extra r ≤ t.expansion &&
    match r, j with
    | .ordinary, _ => true
    | .peel d, .pulls n => d ≤ n
    | .materialize, .row => t.lookup
    | _, _ => false

def replay (j : Job) (t : Target) (r : Trace) : Trace :=
  if allowed j t r then r else .ordinary

theorem valid (j : Job) (t : Target) (r : Trace) :
    allowed j t (replay j t r) = true := by
  unfold replay
  split
  · assumption
  · simp [allowed,extra]

theorem bounded (j : Job) (t : Target) (r : Trace) :
    extra (replay j t r) ≤ t.growth ∧ extra (replay j t r) ≤ t.expansion := by
  have h := valid j t r
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

end Staging
