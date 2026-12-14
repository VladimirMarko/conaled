import PruneChecks

namespace HistoryBlocks
open Branches

/-- A shared tail represents older tests. A binder introduces an unknown
slot. No assignment to untested slots is stored. -/
inductive Facts : Nat → Type
  | empty : Facts n
  | bind : Facts n → Facts (n+1)
  | known : Fin n → Bool → Facts n → Facts n

namespace Facts

def get : Facts n → Fin n → Option Bool
  | .empty, _ => none
  | .bind _, ⟨0, _⟩ => none
  | .bind a, ⟨i+1, h⟩ => a.get ⟨i, Nat.lt_of_succ_lt_succ h⟩
  | .known j b a, i => if i = j then some b else a.get i

def Holds (a : Facts n) (v : Fin n → Bool) :=
  ∀ i b, a.get i = some b → v i = b

theorem fresh (v : Fin n → Bool) : Holds .empty v := by
  intro i b h
  cases h

theorem Holds.bind {v : Fin n → Bool} {a : Facts n} (h : a.Holds v) (b : Bool) :
    a.bind.Holds (extend v b) := by
  intro i
  cases i using Fin.cases with
  | zero => intro c e; cases e
  | succ i => exact h i

theorem Holds.known {v : Fin n → Bool} {a : Facts n} (h : a.Holds v) (i : Fin n) :
    (a.known i (v i)).Holds v := by
  intro j b e
  rw [get] at e
  split at e
  next eq => exact (congrArg v eq).trans (Option.some.inj e)
  next => exact h _ _ e

end Facts

/-- Keep either all tests on the current path or just the immediately
enclosing test. The latter gives a local comparison. -/
inductive Policy where
  | path
  | adjacent

def Policy.retain (mode : Policy) (a : Facts n) : Facts n :=
  match mode with
  | .path => a
  | .adjacent => .empty

def Policy.enter (mode : Policy) (a : Facts n) : Facts (n+1) :=
  match mode with
  | .path => a.bind
  | .adjacent => .empty

def simplify (mode : Policy) : {n : Nat} → P n → Facts n → P n
  | _, .branch i p q, a =>
    match a.get i with
    | some false => simplify mode p ((mode.retain a).known i false)
    | some true => simplify mode q ((mode.retain a).known i true)
    | none => .branch i (simplify mode p ((mode.retain a).known i false))
        (simplify mode q ((mode.retain a).known i true))
  | _, .alt p q, a => .alt (simplify mode p (mode.retain a)) (simplify mode q (mode.retain a))
  | _, .seq p q, a => .seq (simplify mode p (mode.retain a)) (simplify mode q (mode.enter a))
  | _, p, _ => p

/-- Selecting a known arm also respects the record of attempted marks.
The subsequent demand pass observes successes only. -/
theorem simplify_spec (m : Policy) (p : P n)
    (a : Facts n) (v : Fin n → Bool) (h : a.Holds v) :
    (∀ e, run e (simplify m p a) v = run e p v) ∧
    executed (simplify m p a) v = executed p v := by
  induction p with
  | branch i p q ih jh =>
    have keep : (m.retain a).Holds v := by cases m; exact h; exact Facts.fresh _
    have yes := keep.known i
    have valid : a.get i = none ∨ a.get i = some (v i) := by
      cases g : a.get i with
      | none => exact .inl rfl
      | some b => exact .inr (congrArg some (h _ _ g).symm)
    cases k : v i <;> rw [k] at yes valid <;> rcases valid with g | g
    all_goals simp only [simplify, run, executed, k, g, Bool.false_eq_true, ite_false, ite_true]
    all_goals first | exact ih _ _ yes | exact jh _ _ yes
  | alt p q ih jh =>
    have keep : (m.retain a).Holds v := by cases m; exact h; exact Facts.fresh _
    obtain ⟨r, a⟩ := ih _ _ keep
    obtain ⟨s, b⟩ := jh _ _ keep
    simp only [simplify, run, executed, r, a, s, b, implies_true, and_self]
  | seq p q ih jh =>
    have keep : (m.retain a).Holds v := by cases m; exact h; exact Facts.fresh _
    have enter (b : Bool) : (m.enter a).Holds (extend v b) := by
      cases m
      · exact h.bind b
      · exact Facts.fresh _
    obtain ⟨r, a⟩ := ih _ _ keep
    simp only [simplify, run, executed, r, a, (jh _ _ (enter _)).1,
      (jh _ _ (enter _)).2, implies_true, and_self]
  | _ => exact ⟨fun _ => rfl, rfl⟩

end HistoryBlocks
