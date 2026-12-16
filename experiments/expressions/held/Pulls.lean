import Applications.Progress.Streams

/-! Resume a producer at an input budget, including any trailing silent work. -/
namespace Pulls
open Progress

set_option autoImplicit false
set_option warningAsError true

variable {S T A B : Type}

def run (p : Producer S A) (s : S) : Nat → List A × S
  | 0 => ([], s)
  | k+1 =>
    match p s with
    | .inl (a, t) =>
      let r := run p t k
      (a :: r.1, r.2)
    | .inr t => run p t k

def resume (p : Producer S A) (x : List A × S) (k : Nat) :=
  let y := run p x.2 k
  (x.1 ++ y.1, y.2)

theorem split (p : Producer S A) (s : S) (m n : Nat) :
    run p s (m+n) = resume p (run p s m) n := by
  induction m generalizing s with
  | zero => simp [run, resume]
  | succ m ih =>
    rw [Nat.succ_add]
    cases e : p s with
    | inl a => simp [run, e, ih, resume]
    | inr t => simpa [run, e] using ih t

theorem history (p : Producer S A) (s : S) (ns : List Nat) :
    ns.foldl (resume p) ([], s) = run p s ns.sum := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton ns n ih => simp [List.foldl_append, ih, split]

theorem once {p : Producer S A} {s t : S} {a : A} {k : Nat}
    (h : Evaluates p s (a, t) k) : run p s k = ([a], t) := by
  generalize e : (a, t) = v at h
  induction h with
  | done eq => cases e; simp [run, eq]
  | next eq _ ih => simpa [run, eq] using ih e

theorem complete {p : Producer S A} {s t : S} {xs : List A} {k : Nat}
    (h : Delivers p s xs t k) : run p s k = (xs, t) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [split, once h]; simp [resume, ih]

/-- The held slot selects which input to advance. -/
structure Cursor (S T A : Type) where
  left : S
  right : T
  held : Option A
  deriving Repr, DecidableEq

def pair (l : Producer S A) (r : Producer T B) :
    Producer (Cursor S T A) (A × B)
  | ⟨s,t,none⟩ => match l s with
    | .inr u => .inr ⟨u,t,none⟩
    | .inl (a,u) => .inr ⟨u,t,some a⟩
  | ⟨s,t,some a⟩ => match r t with
    | .inr u => .inr ⟨s,u,some a⟩
    | .inl (b,u) => .inl ((a,b),⟨s,u,none⟩)

variable {l : Producer S A} {r : Producer T B} {s u : S} {t v : T}
    {a : A} {b : B} {m n : Nat}

theorem held_next (h : Evaluates r t (b,v) n) :
    Evaluates (pair l r) ⟨u,t,some a⟩ ((a,b),⟨u,v,none⟩) n := by
  generalize e : (b,v) = z at h
  induction h with
  | done eq => cases e; exact .done (by simp [pair, eq])
  | next eq _ ih => exact .next (by simp [pair, eq]) (ih e)

theorem pair_next (hl : Evaluates l s (a,u) m) (hr : Evaluates r t (b,v) n) :
    Evaluates (pair l r) ⟨s,t,none⟩ ((a,b),⟨u,v,none⟩) (m+n) := by
  generalize e : (a,u) = z at hl
  induction hl with
  | done eq =>
    cases e
    rw [Nat.one_add]
    exact .next (by simp [pair, eq]) (held_next hr)
  | next eq _ ih =>
    rw [Nat.succ_add]
    exact .next (by simp [pair, eq]) (ih e)

end Pulls
