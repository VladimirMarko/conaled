import Examples.SlotLibrary.Share

namespace SquareKit.Author.Schedule

variable {V : Type}

/-- Include the original free-occurrence ordinal before removing duplicates. -/
def number (l : DemandsOn V) (i : Nat := 0) : Trace V Nat :=
  (l.zipIdx i).map Prod.swap

@[simp] theorem step (p : V × Bool) (l : DemandsOn V) (i : Nat) :
    number (p :: l) i = (i, p) :: number l (i+1) := by
  simp [number, List.zipIdx_cons]

abbrev Test (V : Type) := V → Bool → Bool

def report (f : Test V) (x : V) (b : Bool) : Failure V :=
  if f x b then some (x, b) else none

def first (f : Test V) (l : DemandsOn V) (i : Nat := 0) :=
  run (report f) (number l i)

theorem head (f : Test V) (x : V) (b : Bool) (l : DemandsOn V) (i : Nat) :
    first f ((x, b) :: l) i =
      if f x b then some (i, x, b) else first f l (i+1) := by
  unfold first
  rw [step, run, report]
  cases f x b <;> rfl

theorem lower {f : Test V} {l : DemandsOn V} {i j : Nat} {p : V × Bool}
    (h : first f l i = some (j, p)) : i ≤ j := by
  induction l generalizing i with
  | nil => cases h
  | cons a l ih =>
    rcases a with ⟨x, b⟩
    rw [head] at h
    split at h
    · cases h; exact Nat.le_refl _
    · exact Nat.le_of_succ_le (ih h)

variable [DecidableEq V]
def onlyAt (x : V) (t : Bool → Bool) : Test V :=
  fun y b => if x = y then t b else false

theorem localize {f : Test V} {l : DemandsOn V} {i j : Nat} {x : V} {b : Bool}
    (h : first f l i = some (j, x, b)) :
    first (onlyAt x (f x)) l i = some (j, x, b) := by
  induction l generalizing i with
  | nil => cases h
  | cons a l ih =>
    rcases a with ⟨y, c⟩
    rw [head] at h ⊢
    split at h
    next e => cases h; simp [onlyAt, e]
    next e =>
      have ok : onlyAt x (f x) y c ≠ true := by
        by_cases eq : x = y
        · subst y; simpa [onlyAt] using e
        · simp [onlyAt, eq]
      rw [ite_eq_right ok]
      exact ih h

theorem earlier {f : Test V} {l : DemandsOn V} {i j : Nat} {p : V × Bool} {x : V}
    (h : first (onlyAt x (f x)) l i = some (j, p)) :
    first f l i = some (j, p) ∨ ∃ k q, first f l i = some (k, q) ∧ k < j := by
  induction l generalizing i with
  | nil => cases h
  | cons a l ih =>
    rcases a with ⟨y, c⟩
    rw [head] at h ⊢
    split at h
    next e =>
      simp [onlyAt] at e
      obtain ⟨rfl, e⟩ := e
      exact Or.inl (by rw [ite_eq_left e]; exact h)
    next =>
      split
      · exact Or.inr ⟨_, _, rfl, lower h⟩
      · exact ih h

theorem determined {f : Test V} {l r : DemandsOn V}
    (h : ∀ x, first (onlyAt x (f x)) l = first (onlyAt x (f x)) r) :
    first f l = first f r := by
  have go (a b : DemandsOn V)
      (eq : ∀ x, first (onlyAt x (f x)) a = first (onlyAt x (f x)) b)
      (j : Nat) (p : V × Bool) (e : first f a = some (j, p)) :
      first f b = some (j, p) ∨ ∃ k q, first f b = some (k, q) ∧ k < j := by
    rcases p with ⟨x, y⟩
    exact earlier ((eq x).symm.trans (localize e))
  cases a : first f l with
  | none =>
    cases b : first f r with
    | none => rfl
    | some p =>
      rcases p with ⟨i, p⟩
      have t := go r l (fun x => (h x).symm) i p b
      simp [a] at t
  | some p =>
    rcases p with ⟨i, p⟩
    rcases go l r h i p a with e | ⟨j, q, e, lt⟩
    · exact e.symm
    rcases go r l (fun x => (h x).symm) j q e with d | ⟨k, u, d, lt'⟩
    · rw [a] at d; cases d; exact False.elim (Nat.lt_irrefl _ lt)
    · rw [a] at d; cases d; exact False.elim (Nat.lt_asymm lt lt')

/-- Allow just those failure patterns that a replacement can realize.
The always-passing pattern is needed to isolate each name. -/
theorem observable_iff (available : (Bool → Bool) → Prop)
    (pass : available (fun _ => false)) (l r : DemandsOn V) :
    (∀ f : Test V, (∀ x, available (f x)) → first f l = first f r) ↔
    ∀ x t, available t → first (onlyAt x t) l = first (onlyAt x t) r := by
  constructor
  · intro h x t ht
    apply h
    intro y
    by_cases e : x = y
    · unfold onlyAt; simpa [e] using ht
    · unfold onlyAt; simpa [e] using pass
  · intro h f hf
    exact determined (fun x => h x _ (hf x))

end SquareKit.Author.Schedule
