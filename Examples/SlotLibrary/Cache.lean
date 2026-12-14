import Examples.SlotLibrary.First

namespace SquareKit.Author.Schedule

variable {V P : Type}

inductive Status where
  | malformed
  | ordinary
  | value
  deriving DecidableEq, Repr

def Status.reject : Status → Bool → Bool
  | .malformed, _ => true
  | .ordinary, b => b
  | .value, _ => false

def reject (s : V → Status) : Test V := fun x => (s x).reject

theorem stable (s : V → Status) : Stable (report (reject s)) := by
  intro x
  unfold report reject
  cases s x <;> simp [Status.reject]

def names (a : Trace V P) := a.map (fun e => e.2.1)

variable [DecidableEq V]

def table (s : V → Status) (a : Trace V P) :=
  (names a).dedup.map (fun x => (x, s x))

theorem table_keys (s : V → Status) (a : Trace V P) :
    (table s a).map Prod.fst = (names a).dedup := by
  simp [table, Function.comp_def]

theorem once (s : V → Status) (a : Trace V P) :
    ((table s a).map Prod.fst).Nodup := by
  rw [table_keys]
  exact List.nodup_dedup _

theorem cached {x : V} {l : List V} (h : x ∈ l) (s : V → Status) :
    (l.map (fun y => (y, s y))).lookup x = some (s x) := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.map_cons, List.lookup_cons]
    by_cases e : x = y
    · subst y; simp
    · simp [beq_eq_false_iff_ne.mpr e, ih (List.mem_of_ne_of_mem e h)]

/-- Materialize all required statuses, then inspect occurrences in order. -/
def check (a : Trace V P) (s : V → Status) :=
  let t := table s a
  run (fun x b => (t.lookup x).bind (fun v => report (fun _ => v.reject) x b)) a

omit [DecidableEq V] in
theorem run_congr {Y} (a : Trace V P) (f g : V → Bool → Option Y)
    (h : ∀ x ∈ names a, f x = g x) : run f a = run g a := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    rcases e with ⟨i, x, b⟩
    rw [run, run, h x (by simp [names]), ih (by
      intro y m
      exact h y (List.mem_cons_of_mem _ m))]

theorem check_run (a : Trace V P) (s : V → Status) :
    check a s = run (report (reject s)) a := by
  unfold check
  apply run_congr
  intro x h
  funext b
  simp only [table, cached (List.mem_dedup.mpr h)]
  rfl

def schedule (l : DemandsOn V) := compact (number l)

theorem shared (l : DemandsOn V) (s : V → Status) :
    check (schedule l) s = first (reject s) l :=
  (check_run _ _).trans (compact_run (stable s) _)

end SquareKit.Author.Schedule
