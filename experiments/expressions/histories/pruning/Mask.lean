import Samples

/-! Demand on successful Boolean results. A summary reports which values of
the newest slot might still give a success. Other slots are unconstrained. -/
namespace HistoryBlocks
open Branches

structure Mask where
  low : Bool
  high : Bool
  deriving DecidableEq, Repr

namespace Mask

def all : Mask := ⟨true, true⟩
def none : Mask := ⟨false, false⟩
def get (d : Mask) (b : Bool) := if b then d.high else d.low
def union (p q : Mask) : Mask := ⟨p.low || q.low, p.high || q.high⟩
def keep (d : Mask) (xs : Runs) := xs.filter fun p => d.get p.2

theorem get_union (p q : Mask) (b : Bool) :
    (p.union q).get b = (p.get b || q.get b) := by cases b <;> rfl

theorem keep_all (xs : Runs) : all.keep xs = xs := by simp [keep, get, all]
theorem keep_none (xs : Runs) : none.keep xs = [] := by simp [keep, get, none]

theorem keep_join (d : Mask) (xs : Runs) (k : Bool → Runs) :
    d.keep (joinRuns xs k) = joinRuns xs (fun b => d.keep (k b)) := by
  simp only [keep, joinRuns, List.filter_flatMap, List.filter_map, Function.comp_def]

theorem skip (d : Mask) (xs : Runs) (k : Bool → Runs)
    (h : ∀ b, d.get b = false → k b = []) :
    joinRuns (d.keep xs) k = joinRuns xs k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases a : d.get x.2
    · simpa [joinRuns, keep, a, h _ a] using ih
    · simp only [keep, joinRuns] at ih
      simp [joinRuns, keep, a, ih]

end Mask

def newest (v : Fin n → Bool) := if h : 0 < n then v ⟨0,h⟩ else false

theorem newest_extend (v : Fin n → Bool) (b : Bool) : newest (extend v b) = b := rfl

/-- Drop empty alternatives. No permutation or deduplication. -/
def choice : P n → P n → P n
  | .fail, q => q
  | p, .fail => p
  | p, q => .alt p q

theorem choice_run (e : Bool → List Bool) (p q : P n) (v : Fin n → Bool) :
    run e (choice p q) v = run e p v ++ run e q v := by
  unfold choice
  split <;> simp [run]

end HistoryBlocks
