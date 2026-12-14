import Examples.SlotLibrary.Binding

namespace SquareKit.Author.Schedule
open DependentTheoryMaps Positions
variable {V W Z : Type} (S : Binding) (r : S.Symbol → Nat → Bool)
  (σ : V → Raw S W) (s : W → Status)

def inner (x : V) (b : Bool) := first (reject s) (requirements S r W b (σ x))

theorem inner_stable : Stable (inner S r σ s) := by
  intro x
  unfold inner
  cases σ x with
  | var y =>
    change first (reject s) [(y, true)] = none → first (reject s) [(y, false)] = none
    rw [head, head]
    unfold reject
    cases s y <;> simp [Status.reject]
  | app a xs => exact id

variable [DecidableEq V] [DecidableEq W]

/-- Keep the outer occurrence and the inner occurrence as separate coordinates. -/
def splice (a : Trace V Nat) :=
  run (fun x b => check (schedule (requirements S r W b (σ x))) s) a

theorem spliced (l : DemandsOn V) :
    splice S r σ s (schedule l) = run (inner S r σ s) (number l) := by
  unfold splice
  simp only [shared]
  exact compact_run (inner_stable S r σ s) _

variable (v : S.Symbol → Bool) (τ : W → Raw S Z)

omit [DecidableEq V] [DecidableEq W] in
theorem expanded (l : DemandsOn V) (i : Nat) :
    (run (inner S r σ (statuses S v r τ)) (number l i)).map (fun e => e.2.2) =
      conflict S v r W Z τ (l.flatMap (fun p => requirements S r W p.2 (σ p.1))) := by
  induction l generalizing i with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x, b⟩
    rw [step, run, List.flatMap_cons, conflict, List.find?_append]
    have h := forget S v r τ (requirements S r W b (σ x)) 0
    unfold conflict at h
    rw [← h]
    unfold inner
    cases first (reject (statuses S v r τ)) (requirements S r W b (σ x)) with
    | none => exact ih (i+1)
    | some => rfl

theorem after_edit (b : Bool) (t : Raw S V) :
    (splice S r σ (statuses S v r τ) (schedule (requirements S r V b t))).map
      (fun e => e.2.2) =
      conflict S v r W Z τ (requirements S r W b (replaceAll S V W σ t)) := by
  rw [spliced, expanded]
  unfold requirements replaceAll
  rw [uses_subst]

theorem stages_ok (b : Bool) (t : Raw S V) :
    Permits S (policy S v r) Z b (replaceAll S W Z τ (replaceAll S V W σ t)) ↔
      Permits S (policy S v r) V b t ∧
        check (schedule (requirements S r V b t)) (statuses S v r σ) = none ∧
        splice S r σ (statuses S v r τ) (schedule (requirements S r V b t)) = none := by
  rw [accepted_iff, accepted, ← after_edit, clear, Option.map_eq_none_iff, and_assoc]

end SquareKit.Author.Schedule
