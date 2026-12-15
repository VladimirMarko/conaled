import Examples.NumberedProbe

/-! A bounded prefix of a stream determines one finite power. A uniform implementation forces a hit. -/
namespace BoundedProbe.Numbered.Search

variable (p : Nat → Bool)

def first : Nat → Option Nat
  | 0 => none
  | n+1 => (first n).or (if p n then some n else none)

theorem found {n k : Nat} (h : first p n = some k) : p k = true ∧ k < n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    simp only [first] at h
    cases he : first p n with
    | none =>
      rw [he] at h
      cases hn : p n <;> simp [hn] at h
      subst k
      exact ⟨hn, Nat.lt_succ_self _⟩
    | some j =>
      rw [he] at h
      cases h
      exact ⟨(ih he).1, Nat.lt_succ_of_lt (ih he).2⟩

theorem persisted {m n k : Nat} (h : first p m = some k) (le : m ≤ n) :
    first p n = some k := by
  induction le with
  | refl => exact h
  | step _ ih => rw [first, ih]; rfl

theorem missed {n : Nat} (h : first p n = none) {k : Nat} (hk : k < n) : p k = false := by
  by_contra bad
  have e : p k = true := Bool.eq_true_of_not_eq_false bad
  have ex : ∃ j, first p (k+1) = some j := by
    rw [first, e]
    cases first p k <;> simp
  obtain ⟨j,r⟩ := ex
  rw [persisted p r hk] at h
  contradiction

theorem late {A : Type} [Monoid A] (s : Index A) (x : A) {k : Nat}
    (le : s.bound ≤ k) : x ^ k.factorial = x ^ s.bound.factorial := by
  obtain ⟨n,eq⟩ := Nat.factorial_dvd_factorial le
  have pos := Nat.factorial_pos k
  rw [eq] at pos ⊢
  rw [pow_mul]
  exact (idempotent s x).pow_eq (by intro hn; simp [hn] at pos)

def request : Family := fun _ _ s x _ =>
  match first p (s.bound) with
  | none => x ^ s.bound.factorial
  | some k => x ^ (k+1).factorial

theorem uniform_at {m k : Nat} (e : first p m = some k)
    {A : Type} [Monoid A] (s : Index A) (x : A) (b : A → A) :
    request p A s x b = x ^ (k+1).factorial := by
  unfold request
  cases h : first p (s.bound) with
  | none =>
    have hk : s.bound ≤ k := by
      by_cases le : s.bound ≤ k
      · exact le
      have bad := Nat.lt_of_not_le le
      exact Bool.noConfusion ((found p e).1.symm.trans (missed p h bad))
    exact (late s x (Nat.le_succ_of_le hk)).symm
  | some j =>
    have a := persisted p e (le_max_left m (s.bound))
    have b' := persisted p h (le_max_right m (s.bound))
    cases Option.some.inj (a.symm.trans b')
    rfl

theorem natural : Law (request p) := by
  intro A B _ _ s t f x b c _
  cases h : first p (s.bound) with
  | some k => rw [uniform_at p h, uniform_at p h, map_pow]
  | none =>
    cases r : first p (t.bound) with
    | some k => rw [uniform_at p r, uniform_at p r, map_pow]
    | none =>
      unfold request
      rw [h,r]
      rw [map_pow]
      exact FinitePower.unique _ (Nat.factorial_pos _) (Nat.factorial_pos _)
        (by
          rw [← map_pow]
          exact (map_mul f _ _).symm.trans (congrArg f (idempotent s x)))
        (idempotent t _)

def powerCode (k : Nat) : Code := (Word.generator ^ (k+1).factorial).emit

theorem install {m k : Nat} (h : first p m = some k) :
    Runs (powerCode k) (request p) := by
  intro A _ s x b
  rw [uniform_at p h, powerCode, Word.correct]
  change Word.interpret x b (Word.generator ^ (k+1).factorial) = _
  rw [map_pow]
  change (x * 1) ^ _ = _
  rw [mul_one]

/-- A proof bound using a whole capped word model. The extractor uses `bits` instead. -/
def fuel (t : Code) := (directory (expand t).size).bound

theorem detects {t : Code} (h : Runs t (request p)) : first p (fuel t) ≠ none := by
  intro e
  let n := (expand t).size
  have obs := observes n h
  unfold inspect request at obs
  unfold fuel at e
  rw [show first p (directory n).bound = none from e] at obs
  have idem : IsIdempotentElem (Cap.clip n (expand t)) := by
    rw [obs]
    exact idempotent (directory n) _
  have eq0 : Cap.clip n (expand t) = some ⟨expand t, Nat.le_refl _⟩ := dite_eq_left (Nat.le_refl _)
  have v := Cap.hit.mp ((Cap.clip_cat (expand t) (expand t)).trans (idem.trans eq0))
  have k := congrArg Word.size v
  change ((expand t).cat (expand t)).size = (expand t).size at k
  rw [Word.size_cat] at k
  have exp : Cap.clip n (Word.generator ^ (directory n).bound.factorial) = Cap.clip n (expand t) :=
    (map_pow (Cap.quotient n) Word.generator _).trans obs.symm
  have d := congrArg Word.size (Cap.hit.mp (exp.trans eq0))
  change (Word.generator ^ (directory n).bound.factorial).size = (expand t).size at d
  rw [Cap.generator_size] at d
  have := Nat.factorial_pos (directory n).bound
  omega

theorem iff_hit : (∃ t, Runs t (request p)) ↔ ∃ k, p k = true := by
  constructor
  · rintro ⟨t,h⟩
    cases e : first p (fuel t) with
    | none => exact (detects p h e).elim
    | some k => exact ⟨k, (found p e).1⟩
  · rintro ⟨k,h⟩
    cases e : first p (k+1) with
    | none => exact Bool.noConfusion (h.symm.trans (missed p e (Nat.lt_succ_self k)))
    | some j => exact ⟨powerCode j, install p e⟩

theorem size_exact {t : Code} (h : Runs t (request p)) {m k : Nat} (e : first p m = some k) :
    (expand t).size = (k+1).factorial := by
  let n := (expand t).size
  have a : Cap.clip n (expand t) = some ⟨expand t, Nat.le_refl _⟩ := dite_eq_left (Nat.le_refl _)
  have b := observes n h
  unfold inspect at b
  rw [uniform_at p e] at b
  have c : Cap.clip n (Word.generator ^ (k+1).factorial) = Cap.clip n (expand t) :=
    (map_pow (Cap.quotient n) Word.generator _).trans b.symm
  have d := congrArg Word.size (Cap.hit.mp (c.trans a))
  exact d.symm.trans (Cap.generator_size _)

open FirstOrderCompiler

/-- Compute expanded size by interpreting the term without allocating its word. -/
def counts : Representation.Algebra Op Nat
  | _, _, .point, _ => 0
  | _, _, .join, x => x.1 + x.2
  | _, _, .body, x => x + 1

def width (t : Code) := eval counts t ((),1)

theorem measured (t : Code) : (expand t).size = width t := by
  have h : Representation.Preserves (ops Word.wrap) counts Word.size := by
    intro _ _ op x
    cases op
    · rfl
    · exact Word.size_cat _ _
    · rfl
  exact Representation.natural_realize t _ _ _ _ _ h Word.generator

theorem exponential (k : Nat) : 2 ^ k ≤ (k+1).factorial := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul (by omega) ih

def bits (t : Code) := (width t).log2 + 1

theorem within_bits {t : Code} (h : Runs t (request p)) : first p (bits t) ≠ none := by
  intro e
  cases he : first p (fuel t) with
  | none => exact detects p h he
  | some k =>
    have lt : k < bits t := by
      unfold bits
      rw [← measured, size_exact p h he]
      exact Nat.lt_succ_of_le ((Nat.le_log2 (Nat.factorial_pos _).ne').mpr (exponential k))
    exact Bool.noConfusion ((found p he).1.symm.trans (missed p e lt))

end BoundedProbe.Numbered.Search
