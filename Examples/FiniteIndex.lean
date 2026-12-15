import Examples.BoundedPrefix

/-! Explicit bounded indices support finite probes without selecting an enumeration. -/
namespace BoundedProbe.Numbered

/-- Unused positions are allowed. No inverse or decidable range is required. -/
structure Index (A : Type) where
  bound : Nat
  rank : A → Nat
  small : ∀ x, rank x < bound
  unique : Function.Injective rank

theorem earlier (a : Nat → Nat) (z n : Nat) :
    (∃ i < n, a i = z) ∨ ∀ i < n, a i ≠ z := by
  induction n with
  | zero => exact .inr (fun _ h => (Nat.not_lt_zero _ h).elim)
  | succ n ih =>
    rcases ih with ⟨i,h,e⟩ | h
    · exact .inl ⟨i,Nat.lt_succ_of_lt h,e⟩
    by_cases e : a n = z
    · exact .inl ⟨n,Nat.lt_succ_self _,e⟩
    exact .inr fun i hi => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
      (fun eq => eq.symm ▸ e) (h i)

theorem collision (n : Nat) (a : Nat → Nat) (h : ∀ i ≤ n, a i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ a i = a j := by
  induction n generalizing a with
  | zero => exact (Nat.not_lt_zero _ (h 0 le_rfl)).elim
  | succ n ih =>
    rcases earlier a (a (n+1)) (n+1) with ⟨i,lt,e⟩ | fresh
    · exact ⟨i,n+1,lt,le_rfl,e⟩
    let b (i : Nat) := if a i = n then a (n+1) else a i
    have low (i : Nat) (hi : i ≤ n) : b i < n := by
      have ne := fresh i (Nat.lt_succ_of_le hi)
      have l := h i (Nat.le_succ_of_le hi)
      have r := h (n+1) le_rfl
      unfold b
      split <;> omega
    obtain ⟨i,j,lt,le,e⟩ := ih b low
    refine ⟨i,j,lt,Nat.le_succ_of_le le,?_⟩
    have x := fresh i (Nat.lt_succ_of_le (lt.le.trans le))
    have y := fresh j (Nat.lt_succ_of_le le)
    unfold b at e
    split at e <;> split at e <;> omega

theorem idempotent {A : Type} [Monoid A] (s : Index A) (x : A) :
    IsIdempotentElem (x ^ s.bound.factorial) := by
  obtain ⟨i,j,lt,b,eq⟩ := collision s.bound (fun n => s.rank (x ^ n)) (fun _ _ => s.small _)
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt lt) ((Nat.sub_le j i).trans b)
  have step : x ^ i = x ^ (i+(j-i)) := by rw [Nat.add_sub_of_le lt.le]; exact s.unique eq
  have r := FinitePower.repeat_at x step ((lt.le.trans b).trans (Nat.self_le_factorial _)) m
  rw [← hm] at r
  exact (pow_add _ _ _).symm.trans r

def directory (n : Nat) : Index (Cap n) := by
  have all (x : Cap n) : x ∈ Cap.states n := by
    rcases x with _ | ⟨w,h⟩
    · exact .head _
    · exact .tail _ (List.mem_map.mpr ⟨w,Word.contains n w h,dite_eq_left h⟩)
  refine ⟨(Cap.states n).length, fun x => (Cap.states n).idxOf x,
    fun x => List.idxOf_lt_length_of_mem (all x), ?_⟩
  intro x y eq
  have ex := List.getElem_idxOf (List.idxOf_lt_length_of_mem (all x))
  have ey := List.getElem_idxOf (List.idxOf_lt_length_of_mem (all y))
  dsimp only at eq
  simp only [eq] at ex
  exact ex.symm.trans ey

variable {A B : Type}

def Index.product (s : Index A) (t : Index B) : Index (A × B) where
  bound := s.bound * t.bound
  rank x := s.rank x.1 + s.bound * t.rank x.2
  small x := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (t.small x.2))
    rw [Nat.mul_succ]
    have := s.small x.1
    omega
  unique := by
    rintro ⟨a,b⟩ ⟨x,y⟩ e
    change s.rank a + s.bound * t.rank b = s.rank x + s.bound * t.rank y at e
    have r := congrArg (· % s.bound) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s.small _)] at r
    have h := s.unique r
    subst x
    exact Prod.ext rfl (t.unique (Nat.eq_of_mul_eq_mul_left
      (Nat.zero_lt_of_lt (s.small a)) (Nat.add_left_cancel e)))

def Index.pull (f : B → A) (h : Function.Injective f) (u : Index A) : Index B :=
  ⟨u.bound, fun x => u.rank (f x), fun x => u.small (f x), u.unique.comp h⟩

end BoundedProbe.Numbered
