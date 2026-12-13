import Examples.UniformChoices

/-! Replay the named syntax with and without the generated obligations. -/
namespace SquareKit.NamedChoices.Certificates

def rich : List String :=
  ["family", "n", "given", "v", "below", "succ:n",
   "take", "a", "succ:n", "v", "take", "b", "succ:n", "n",
   "let", "upper", "succ:b", "take", "c", "mux:a:1:upper", "a",
   "let", "k", "double:n", "return", "succ:k", "c"]

theorem generated : Uniform rich (fun _ => True) := by
  apply (uniform_iff _ _).mpr
  change ∀ n v : Nat, True → v < (n + 1) →
    v < (n + 1) ∧ n < (n + 1) ∧ v < (if v = 0 then ((2 * 0) + 1) else (n + 1)) ∧ v < ((2 * n) + 1)
  intros
  try split_ifs at *
  all_goals omega

theorem by_hand : Uniform rich (fun _ => True) := by
  apply (uniform_iff _ _).mpr
  change ∀ n v : Nat, True → v < n + 1 →
    v < n + 1 ∧ n < n + 1 ∧ v < (if v = 0 then 1 else n + 1) ∧ v < 2 * n + 1
  intro n v _ hv
  refine ⟨hv, Nat.lt_succ_self _, ?_, ?_⟩
  · split
    · subst v
      exact Nat.zero_lt_one
    · exact hv
  · rw [two_mul]
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ hv) (Nat.le_add_right _ _))

def program : Family := (parseFamily rich).toOption.get (by decide)

def answer (n v : Nat) : Answer :=
  ([("a", n + 1, v), ("b", n + 1, n), ("c", if v = 0 then 1 else n + 1, v)], 2 * n + 1, v)

/-- Direct route via the semantics of the original machine. -/
theorem exact_run (n v : Nat) (hv : v < n + 1) :
    program.execute n v = .ok (answer n v) := by
  apply (program.checked n ⟨v, hv⟩ _).mpr
  have hc : v < (if v = 0 then 1 else n + 1) := by split <;> omega
  have hr : v < 2 * n + 1 := by omega
  refine .take hv (.take (Nat.lt_succ_self n) (.bind (.take hc (.bind (.result hr)))))

theorem direct_total : Uniform rich (fun _ => True) := by
  change program.Total _
  intro n _ v
  exact ⟨_, exact_run n v.val v.isLt⟩

example (n : Nat) (v : Fin (program.size n)) :
    ∃ a, program.execute n v.val = .ok a ∧ Judgment (program.input n v) program.body a := by
  have h : program.Total (fun _ => True) := generated
  exact h.selection trivial v

example : program.execute 3 1 = .ok ([("a", 4, 1), ("b", 4, 3), ("c", 4, 1)], 7, 1) :=
  exact_run 3 1 (by decide)

example : program.execute 3 0 = .ok ([("a", 4, 0), ("b", 4, 3), ("c", 1, 0)], 7, 0) :=
  exact_run 3 0 (by decide)

example : program.execute 4 1 = .ok ([("a", 5, 1), ("b", 5, 4), ("c", 5, 1)], 9, 1) :=
  exact_run 4 1 (by decide)

def ordered (first second : String) : List String :=
  ["family", "n", "given", "v", "below", "succ:n", "take", "a", "succ:n", "v",
   "let", "d", first, "let", "k", second, "return", "k", "succ:a"]

theorem succ_first : Uniform (ordered "succ:a" "double:d") (fun _ => True) := by
  apply (uniform_iff _ _).mpr
  change ∀ n v : Nat, True → v < n + 1 → v < n + 1 ∧ v + 1 < 2 * (v + 1)
  omega

example : ((parseFamily (ordered "double:a" "succ:d")).toOption.get (by decide)).execute 3 1 =
    .ok ([("a", 4, 1)], 3, 2) := by
  unfold Family.execute
  rw [machine_eq]
  rfl

theorem double_first : ¬ Uniform (ordered "double:a" "succ:d") (fun _ => True) := by
  apply reject_at _ 3 0 [("a", 4, 0)] 19 none 1 1
  exact ⟨by decide, rfl⟩

def restricted : List String :=
  ["family", "n", "given", "v", "below", "succ:n", "return", "n", "0"]

theorem exactly_positive (D : Nat → Prop) :
    Uniform restricted D ↔ ∀ n, D n → 0 < n := by
  rw [uniform_iff]
  change (∀ n v : Nat, D n → v < n + 1 → 0 < n) ↔ _
  exact ⟨fun h n hn => h n 0 hn (Nat.zero_lt_succ n), fun h n _ hn _ => h n hn⟩

example : Uniform restricted (fun n => n > 0) :=
  (exactly_positive _).mpr fun _ hn => hn

example : ¬ Uniform restricted (fun _ => True) := by
  apply reject_at _ 0 0 [] 9 none 0 0
  exact ⟨by decide, rfl⟩

theorem impossible (n v : Nat) (hv : v < n + 1) :
    Counterexample ["family", "n", "given", "v", "below", "succ:n", "return", "0", "v"]
      n v [] 9 none 0 v := by
  refine ⟨hv, ?_⟩
  change (if v < 0 then Trace.ok ([], 0, v) else .failed [] 9 none 0 v) = _
  rw [ite_eq_right (Nat.not_lt_zero _)]

example : Uniform ["family", "n", "given", "v", "below", "0", "return", "0", "v"]
    (fun _ => True) := by
  apply (uniform_iff _ _).mpr
  change ∀ n v : Nat, True → v < 0 → v < 0
  exact fun _ _ _ h => h

end SquareKit.NamedChoices.Certificates
