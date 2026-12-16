import Applications.Matroid.Krasner

/-! # A one-unit tract with a bound on the number of nonzero summands -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.CountingTract

/-- Distinguish the null relation for each bound from the Krasner one. -/
def Carrier (_m : ℕ) := Krasner

variable {m : ℕ}

instance : CommGroupWithZero (Carrier m) := inferInstanceAs (CommGroupWithZero Krasner)

theorem eq_zero_or_one (a : Carrier m) : a = 0 ∨ a = 1 := Krasner.eq_zero_or_one a

instance : NullRelation (Carrier m) :=
  ⟨fun s ↦ nonzeroCount s ≠ 1 ∧ nonzeroCount s ≤ m⟩

theorem null_iff (s : Multiset (Carrier m)) :
    IsNull s ↔ nonzeroCount s ≠ 1 ∧ nonzeroCount s ≤ m := Iff.rfl

variable [Fact (2 ≤ m)]

instance : Tract (Carrier m) where
  empty := by simp [null_iff]
  zero_cons s := by
    classical
    simp [null_iff,nonzeroCount_cons]
  one_not_null := by
    classical
    simp [null_iff]
  scale a {s} hs := by
    have h : (a : Carrier m) = 1 := (eq_zero_or_one _).resolve_left a.ne_zero
    simpa only [h, one_mul, Multiset.map_id'] using hs
  unique_partner_one := by
    classical
    refine ⟨1,?_,?_⟩
    · simp [null_iff,nonzeroCount_cons,Fact.out (p := 2 ≤ m)]
    · intro b h
      exact (eq_zero_or_one b).resolve_left (fun he ↦ by simp [he,null_iff,nonzeroCount_cons] at h)

@[simp] theorem epsilon_eq_one : Tract.epsilon (F := Carrier m) = 1 :=
  (eq_zero_or_one _).resolve_left Tract.epsilon_ne_zero

end Applications.Matroid.Coefficients.CountingTract
