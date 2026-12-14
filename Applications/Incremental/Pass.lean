import Applications.Incremental.Stateful

/-! Stateful repairs for independent rows. A replacement list lets the
producer and consumer choose different keys and invalidation policies. -/
namespace Incremental.Pass

open Stateful


inductive Action where
  | reuse | miss | cold
  deriving DecidableEq, Repr

structure Row (A B : Type) where
  key : A
  result : B
  action : Action
  deriving Repr

variable {A B : Type} (f : A → B)

/-- A missing positional candidate (including deliberate eviction) is cold.
Only the two fallback branches apply the supplied function. -/
def refresh [DecidableEq A] (x : A) : Option (Row A B) → Row A B
  | none => ⟨x, f x, .cold⟩
  | some row =>
    if x = row.key then ⟨x, row.result, .reuse⟩ else ⟨x, f x, .miss⟩

def scan [DecidableEq A] : List A → List (Row A B) → List (Row A B)
  | [], _ => []
  | x :: xs, old => refresh f x old.head? :: scan xs old.tail

/-- Evicting the entire cache on each edit gives whole-stage invalidation. -/
abbrev rows [DecidableEq A] (evict : Bool) : Ops (replacement (List A)) (replacement (List B)) where
  State := List (Row A B)
  init xs := scan f xs []
  repair old xs :=
    let next := scan f xs (if evict then [] else old)
    (next, next.map Row.result)
  observe s := s.map Row.result

def Sound (s : List (Row A B)) : Prop := ∀ r ∈ s, r.result = f r.key

def Valid (xs : List A) (s : List (Row A B)) : Prop :=
  Sound f s ∧ s.map Row.result = xs.map f

theorem scan_valid [DecidableEq A] (xs : List A) (s : List (Row A B))
    (h : Sound f s) : Valid f xs (scan f xs s) := by
  induction xs generalizing s with
  | nil => exact ⟨by simp [scan, Sound], rfl⟩
  | cons x xs ih =>
    have tail := ih s.tail (fun r hr => h r (List.mem_of_mem_tail hr))
    have first : (refresh f x s.head?).key = x ∧ (refresh f x s.head?).result = f x := by
      cases s with
      | nil => exact ⟨rfl, rfl⟩
      | cons r rs =>
        have hr := h r (by simp)
        simp only [List.head?_cons, refresh]
        split
        · subst x; exact ⟨rfl, hr⟩
        · exact ⟨rfl, rfl⟩
    constructor
    · intro r hr
      rcases List.mem_cons.mp hr with eq | mem
      · subst r; rw [first.1, first.2]
      · exact tail.1 r mem
    · exact congrArg₂ List.cons first.2 tail.2

theorem rows_laws [DecidableEq A] (evict : Bool) :
    Laws (List.map f) (rows f evict) (Valid f) where
  init xs := scan_valid f xs [] (by simp [Sound])
  repair _ s xs h := by
    apply scan_valid
    split
    · simp [Sound]
    · exact h.1
  observe _ _ h := h.2
  boundary _ _ _ _ := rfl

end Incremental.Pass

namespace Incremental.Stateful

variable {A B : ChangeObj} {f : A.X → B.X} {r : Ops A B}
    {Valid : A.X → r.State → Prop}

def Ops.replay (p : Ops A B) (s : p.State) (ds : List A.Delta) : p.State :=
  ds.foldl (fun t d => (p.repair t d).1) s

theorem Laws.replay (h : Laws f r Valid) (x : A.X) (s : r.State)
    (hs : Valid x s) (ds : List A.Delta) :
    r.observe (r.replay s ds) = f (ds.foldl A.update x) := by
  induction ds generalizing x s with
  | nil => exact h.observe x s hs
  | cons d ds ih => exact ih _ _ (h.repair x s d hs)

end Incremental.Stateful
