import Examples.SlotLibrary.Cache

namespace SquareKit.Author.Schedule

variable {V P : Type} [DecidableEq V]

def fetch (s : V → Status) (memo : List (V × Status)) (x : V) :=
  match memo.lookup x with
  | some v => (v, memo)
  | none => let v := s x; (v, (x, v) :: memo)

def scan (s : V → Status) : List (V × Status) → Trace V P → Option (Entry V P)
  | _, [] => none
  | memo, (i, x, b) :: a =>
    let (v, m) := fetch s memo x
    if v.reject b then some (i, x, b) else scan s m a

theorem scan_run (s : V → Status) (a : Trace V P) (memo : List (V × Status))
    (h : ∀ x v, memo.lookup x = some v → v = s x) :
    scan s memo a = run (report (reject s)) a := by
  induction a generalizing memo with
  | nil => rfl
  | cons p a ih =>
    rcases p with ⟨i, x, b⟩
    have k : ∀ y v, ((x, s x) :: memo).lookup y = some v → v = s y := by
      intro y v
      by_cases e : y = x
      · subst y; simp [eq_comm]
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr e]
        exact h y v
    rw [scan, run, fetch, report, reject]
    cases e : memo.lookup x with
    | some v =>
      rw [h x v e]
      dsimp only
      cases (s x).reject b
      · exact ih memo h
      · rfl
    | none =>
      dsimp only
      cases (s x).reject b
      · exact ih _ k
      · rfl

/-- Classify on first use. Each query starts from an empty table. -/
def demand (a : Trace V P) (s : V → Status) := scan s [] a

theorem demand_eq (s : V → Status) (a : Trace V P) : demand a s = check a s :=
  (scan_run s a [] (by simp)).trans (check_run a s).symm

end SquareKit.Author.Schedule
