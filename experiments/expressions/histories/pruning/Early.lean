import Families

namespace HistoryBlocks
open Branches

/-- Move a rejecting test outside a binder when it reads an older slot.
Keep the producer once. Slot zero can only be read inside the binder. -/
def guardBefore (p : P n) (i : Fin (n+1)) (q : P (n+1)) : P n :=
  Fin.cases (.seq p (.branch 0 .fail q))
    (fun j => .branch j .fail (.seq p q)) i

theorem guard_run (e : Bool → List Bool) (p : P n) (i : Fin (n+1)) (q : P (n+1))
    (v : Fin n → Bool) :
    run e (guardBefore p i q) v = run e (.seq p (.branch i .fail q)) v := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    have hv (b : Bool) : extend v b j.succ = v j := by simp [extend]
    cases h : v j <;> simp [guardBefore, run, hv, h, joinRuns]

theorem guard_nodes (p : P n) (i : Fin (n+1)) (q : P (n+1)) :
    nodes (guardBefore p i q) = nodes (.seq p (.branch i .fail q)) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    simp [guardBefore, nodes]
    omega

def bindEarly (p : P n) : P (n+1) → P n
  | .branch i .fail q => guardBefore p i q
  | q => .seq p q

theorem bindEarly_run (e : Bool → List Bool) (p : P n) (q : P (n+1)) (v : Fin n → Bool) :
    run e (bindEarly p q) v = run e (.seq p q) v := by
  unfold bindEarly
  split
  · exact guard_run ..
  · rfl

theorem bindEarly_nodes (p : P n) (q : P (n+1)) :
    nodes (bindEarly p q) = nodes (.seq p q) := by
  unfold bindEarly
  split
  · exact guard_nodes ..
  · rfl

def early : {n : Nat} → P n → P n
  | _, .alt p q => .alt (early p) (early q)
  | _, .branch i p q => .branch i (early p) (early q)
  | _, .seq p q => bindEarly (early p) (early q)
  | _, p => p

theorem early_run (e : Bool → List Bool) (p : P n) (v : Fin n → Bool) :
    run e (early p) v = run e p v := by
  induction p with
  | alt p q ih jh | branch _ p q ih jh => simp only [early, run, ih, jh]
  | seq p q ih jh => simp only [early, bindEarly_run, run, ih, jh]
  | _ => rfl

theorem early_nodes (p : P n) : nodes (early p) = nodes p := by
  induction p with
  | alt p q ih jh | branch _ p q ih jh | seq p q ih jh =>
    simp only [early, bindEarly_nodes, nodes, ih, jh]
  | _ => rfl

end HistoryBlocks
