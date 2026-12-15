import Examples.SearchRecognition
import Examples.FinitePower

/-! A pulse separates the all-false case from any finite prefix of observations. -/
namespace BoundedProbe.Numbered.Search

def silent (_ : Nat) := false
def pulse (k i : Nat) := decide (k = i)

theorem no_program : ¬ Available (request silent) := by
  intro h
  obtain ⟨_,e⟩ := (iff_hit silent).mp h
  contradiction

theorem pulse_program (k : Nat) : Available (request (pulse k)) :=
  (iff_hit _).mpr ⟨k,decide_eq_true rfl⟩

theorem hidden (k n : Nat) (le : n ≤ k) : first (pulse k) n = none := by
  cases e : first (pulse k) n with
  | none => rfl
  | some j =>
    obtain ⟨h,l⟩ := found _ e
    exact ((Nat.ne_of_gt (l.trans_le le)) (of_decide_eq_true h)).elim

theorem undetected {A : Type} [Monoid A] (s : Index A) (k : Nat) (le : s.bound ≤ k)
    (x : A) (b : A → A) : request (pulse k) A s x b = request silent A s x b := by
  have e : first silent s.bound = none := by
    cases h : first silent s.bound with
    | none => rfl
    | some j => have := (found _ h).1; contradiction
  unfold request
  rw [hidden k s.bound le,e]

def query (p : Nat → Bool) : Problem := ⟨request p,natural p⟩

theorem no_local_decider (f : Problem → Bool)
    (exactly : ∀ r, f r = true ↔ Available r.val)
    (locality : ∃ n, ∀ p, (∀ i < n, p i = false) → f (query p) = f (query silent)) :
    False := by
  obtain ⟨n,h⟩ := locality
  have e := (exactly (query (pulse n))).mpr (pulse_program n)
  rw [h (pulse n) (fun i hi => decide_eq_false (Nat.ne_of_gt hi))] at e
  exact no_program ((exactly _).mp e)

def capped (n : Nat) : Index (FinitePower.Cap n) :=
  ⟨n+1,FinitePower.size,fun x => (x : Fin (n+1)).isLt,fun _ _ h => FinitePower.eq h⟩

def trial (k n : Nat) :=
  (first (pulse k) (n+1),FinitePower.size (request (pulse k) _ (capped n) (FinitePower.clip n 1) id))

private theorem trial_small : trial 2 1 = (none,1) := by decide
private theorem trial_large : trial 2 7 = (some 2,6) := by decide

def answer (p : Nat → Bool) : Witness (request p) → Option Nat :=
  fun w => match extract p w with
  | .inl ⟨i,_⟩ => some i
  | .inr _ => none

def six : Witness (request (pulse 2)) := .inl ⟨powerCode 2,install _ (m := 3) rfl⟩

private theorem answer_six : answer (pulse 2) six = some 2 := by decide
private theorem answer_silent : answer silent (.inr ⟨no_program⟩) = none := rfl

theorem later (k : Nat) : first (pulse k) (k+1) = some k := by
  rw [first, hidden k k le_rfl]
  simp [pulse]

/-- A hit at k forces exactly (k+1)! symbols in the expanded word,
even if a term names an intermediate value once and uses it repeatedly. -/
theorem expansion (k : Nat) {t : Code} (law : Runs t (request (pulse k))) :
    (expand t).size = (k+1).factorial :=
  size_exact _ law (later k)

private theorem first_before_pulse : first (pulse 63) 63 = none := hidden 63 63 le_rfl
private theorem first_at_pulse : first (pulse 63) 64 = some 63 := later 63

private theorem bits_six : bits (powerCode 2) = 3 := by decide
private theorem width_six : (width (powerCode 2), first (pulse 2) (bits (powerCode 2))) = (6,some 2) := by decide

end BoundedProbe.Numbered.Search
