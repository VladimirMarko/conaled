import Examples.SlotLibrary.Cache

namespace SquareKit.Author.Schedule
variable {V P : Type} [DecidableEq V]

/-- Fail every test on x for an ordinary request, or just the value tests for a
value request. Other names always pass. -/
def witness (x : V) (b : Bool) : V → Status :=
  fun y => if x = y then (if b then .ordinary else .malformed) else .value

theorem witness_test (x y : V) (b c : Bool) :
    reject (witness x b) y c = true ↔ x = y ∧ (b = false ∨ c = true) := by
  by_cases h : x = y <;> cases b <;> cases c <;> simp [witness, reject, h, Status.reject]

theorem exposed (l : Trace V P) (prev : DemandsOn V) (i : P) (x : V) (b : Bool)
    (m : (i, x, b) ∈ trim prev l) :
    seen prev x b = false ∧ run (report (reject (witness x b))) (trim prev l) = some (i, x, b) := by
  induction l generalizing prev with
  | nil => cases m
  | cons a l ih =>
    rcases a with ⟨j, y, c⟩
    rw [trim] at m ⊢
    split
    next e =>
      rw [ite_eq_left e] at m
      exact ih prev m
    next e =>
      rw [ite_eq_right e] at m
      rcases List.mem_cons.mp m with r | r
      · cases r
        simp [e, run, report, witness_test]
      obtain ⟨hn, hr⟩ := ih _ r
      have hp : seen prev x b = false := by
        simp only [seen, decide_eq_false_iff_not] at hn ⊢
        exact fun z => hn (z.imp (List.mem_cons_of_mem _) (And.imp_right (List.mem_cons_of_mem _)))
      have hy : reject (witness x b) y c ≠ true := by
        rw [ne_eq, witness_test]
        rintro ⟨rfl, h⟩
        cases c <;> cases b <;> simp [seen] at h hn
      exact ⟨hp, by simp [run, report, hy, hr]⟩

theorem reachable (l : DemandsOn V) (i : Nat) (x : V) (b : Bool)
    (m : (i, x, b) ∈ schedule l) :
    first (reject (witness x b)) l = some (i, x, b) :=
  (compact_run (stable _) (number l)).symm.trans (exposed _ [] _ _ _ m).2

omit [DecidableEq V] in
theorem run_mem (s : V → Status) (a : Trace V P) {e : Entry V P}
    (h : run (report (reject s)) a = some e) : e ∈ a := by
  induction a with
  | nil => cases h
  | cons p l ih =>
    rcases p with ⟨i, x, b⟩
    rw [run, report] at h
    cases e : reject s x b <;> simp [e] at h
    · exact List.mem_cons_of_mem _ (ih h)
    · subst_vars; exact List.mem_cons_self

/-- If every status is available, membership is exactly observability as a first error. -/
theorem visible (l : DemandsOn V) (e : Entry V Nat) :
    e ∈ schedule l ↔ ∃ s : V → Status, first (reject s) l = some e := by
  rcases e with ⟨i, x, b⟩
  exact ⟨fun m => ⟨_, reachable l i x b m⟩,
    fun ⟨s, h⟩ => run_mem s _ ((compact_run (stable s) (number l)).trans h)⟩


theorem unique (l : DemandsOn V) {i j : Nat} {x : V} {b : Bool}
    (h : (i, x, b) ∈ schedule l) (k : (j, x, b) ∈ schedule l) : i = j := by
  have e := (reachable _ _ _ _ h).symm.trans (reachable _ _ _ _ k)
  exact congrArg Prod.fst (Option.some.inj e)

omit [DecidableEq V] in
theorem failed_after {f : Test V} {l : DemandsOn V} {i j : Nat} {x : V} {b : Bool}
    (h : first f l i = some (j, x, b)) :
    f x b = true ∧ ∃ a d, l = a ++ (x, b) :: d ∧ j = i + a.length ∧
      ∀ p ∈ a, f p.1 p.2 = false := by
  induction l generalizing i with
  | nil => cases h
  | cons p l ih =>
    rcases p with ⟨y, c⟩
    rw [head] at h
    split at h
    next e =>
      cases h
      exact ⟨e, [], l, rfl, rfl, by simp⟩
    next e =>
      obtain ⟨fail, a, d, rfl, k, ok⟩ := ih h
      refine ⟨fail, (y, c) :: a, d, rfl, by rw [List.length_cons]; omega, ?_⟩
      intro p m
      rcases List.mem_cons.mp m with rfl | r
      · simpa using e
      · exact ok p r

end SquareKit.Author.Schedule
