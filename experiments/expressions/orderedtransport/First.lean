import Position

namespace Passage

variable {α : Type} [DecidableEq α]

def first : List α → List α → Option Nat
  | [], [] => none
  | a :: as, b :: bs => if a = b then (first as bs).map Nat.succ else some 0
  | _, _ => some 0

theorem first_none {xs ys : List α} : first xs ys = none ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [first]
  | cons a as ih =>
    cases ys with
    | nil => simp [first]
    | cons b bs =>
      rw [first]
      split <;> simp_all

theorem first_some {xs ys : List α} {n : Nat} (h : first xs ys = some n) :
    xs[n]? ≠ ys[n]? ∧ ∀ i < n, xs[i]? = ys[i]? := by
  induction xs generalizing ys n with
  | nil =>
    cases ys <;> simp [first] at h
    subst n
    simp
  | cons a as ih =>
    cases ys with
    | nil =>
      simp [first] at h
      subst n
      simp
    | cons b bs =>
      rw [first] at h
      split at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨bad, same⟩ := ih hm
        refine ⟨by simpa, ?_⟩
        rintro (_|i) hi
        · simp_all
        · simpa using same i (Nat.lt_of_succ_lt_succ hi)
      · cases h
        simp_all
end Passage
