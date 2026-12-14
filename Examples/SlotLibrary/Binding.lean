import Examples.SlotLibrary.Cache

namespace SquareKit.Author.Schedule
open DependentTheoryMaps

variable (S : Binding) (v : S.Symbol → Bool) (r : S.Symbol → Nat → Bool)
  {V W : Type}

/-- The recursive check is independent of the incoming demand. -/
def classify (t : Raw S W) : Status :=
  if fitsTest S v r W false t then
    match t with
    | .var _ => .value
    | .app s _ => if v s then .value else .ordinary
  else .malformed

theorem classify_eq (t : Raw S W) (b : Bool) :
    (classify S v r t).reject b = !(fitsTest S v r W b t) := by
  cases t with
  | var => cases b <;> rfl
  | app s xs =>
    simp only [classify, fitsTest, Bool.not_false, Bool.true_or, Bool.true_and]
    generalize decide (∀ i, fitsTest S v r _ (r s i.val) (xs i) = true) = k
    cases v s <;> cases b <;> cases k <;> rfl

def statuses (σ : V → Raw S W) (x : V) := classify S v r (σ x)

theorem forget (σ : V → Raw S W) (l : DemandsOn V) (i : Nat) :
    (first (reject (statuses S v r σ)) l i).map Prod.snd = conflict S v r V W σ l := by
  induction l generalizing i with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x, b⟩
    rw [head, conflict, List.find?_cons]
    simp only [reject, statuses, classify_eq]
    cases e : fitsTest S v r W b (σ x)
    · rfl
    · exact ih (i+1)

variable [DecidableEq V]

theorem matches_conflict (σ : V → Raw S W) (l : DemandsOn V) :
    (check (schedule l) (statuses S v r σ)).map Prod.snd = conflict S v r V W σ l := by
  rw [shared, forget]

theorem accepted (σ : V → Raw S W) (b : Bool) (t : Raw S V) :
    Permits S (policy S v r) W b (replaceAll S V W σ t) ↔
      Permits S (policy S v r) V b t ∧
      check (schedule (requirements S r V b t)) (statuses S v r σ) = none := by
  rw [accepted_iff, ← matches_conflict, clear, Option.map_eq_none_iff]

def possible (W : Type) (t : Bool → Bool) :=
  ∃ u : Raw S W, (classify S v r u).reject = t

theorem probes (w : W) (l a : DemandsOn V) :
    (∀ σ : V → Raw S W, check (schedule l) (statuses S v r σ) =
      check (schedule a) (statuses S v r σ)) ↔
      ∀ x t, possible S v r W t →
        first (onlyAt x t) l = first (onlyAt x t) a := by
  have pass : possible S v r W (fun _ => false) :=
    ⟨.var w, by funext b; cases b <;> rfl⟩
  rw [← observable_iff _ pass]
  simp only [shared]
  constructor
  · intro h f hf
    choose σ hσ using hf
    have e : reject (statuses S v r σ) = f := funext hσ
    rw [← e]
    exact h σ
  · intro h σ
    exact h _ (fun x => ⟨σ x, rfl⟩)

end SquareKit.Author.Schedule
