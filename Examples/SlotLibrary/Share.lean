import Examples.SlotLibrary

namespace SquareKit.Author.Schedule

variable {V P Y : Type}

abbrev Entry (V P : Type) := P × V × Bool
abbrev Trace (V P : Type) := List (Entry V P)

/-- A stronger test can fail more often. Its result can be different. -/
def Stable (f : V → Bool → Option Y) :=
  ∀ x, f x true = none → f x false = none

def run (f : V → Bool → Option Y) : Trace V P → Option (P × Y)
  | [] => none
  | (i, x, b) :: l =>
    match f x b with
    | some y => some (i, y)
    | none => run f l

variable [DecidableEq V]

def seen (prev : DemandsOn V) (x : V) (b : Bool) :=
  decide ((x, true) ∈ prev ∨ b = false ∧ (x, false) ∈ prev)

/-- Keep the first request for a name and the first later strengthening. -/
def trim : DemandsOn V → Trace V P → Trace V P
  | _, [] => []
  | prev, (i, x, b) :: l =>
    if seen prev x b then trim prev l
    else (i, x, b) :: trim ((x, b) :: prev) l

def compact (l : Trace V P) := trim [] l

theorem trim_run {f : V → Bool → Option Y} (h : Stable f) (l : Trace V P)
    (prev : DemandsOn V) (ok : ∀ x b, (x, b) ∈ prev → f x b = none) :
    run f (trim prev l) = run f l := by
  induction l generalizing prev with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨i, x, b⟩
    rw [trim]
    split
    next yes =>
      have pass : f x b = none := by
        simp only [seen, decide_eq_true_eq] at yes
        rcases yes with v | ⟨rfl, v⟩
        · cases b
          · exact h _ (ok _ _ v)
          · exact ok _ _ v
        · exact ok _ _ v
      simp only [run, pass]
      exact ih prev ok
    next =>
      simp only [run]
      cases e : f x b with
      | some => rfl
      | none =>
        apply ih
        rintro y c m
        rcases List.mem_cons.mp m with r | r
        · cases r; exact e
        · exact ok _ _ r

theorem compact_run {f : V → Bool → Option Y} (h : Stable f) (l : Trace V P) :
    run f (compact l) = run f l :=
  trim_run h l [] (by simp)

end SquareKit.Author.Schedule
