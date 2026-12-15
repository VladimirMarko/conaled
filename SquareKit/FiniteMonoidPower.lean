module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Factorial.Basic

/-! The unique idempotent positive power of an element of a finite monoid
is preserved by every monoid homomorphism. -/
@[expose] public section
namespace FinitePower
variable {A : Type*} {B : Type*} [Monoid A] [Monoid B]

/-- The exponent reaches the periodic part and is divisible by the period. -/
def power [Fintype A] (x : A) := x ^ (Fintype.card A).factorial

theorem repeat_at (x : A) {i d k : Nat} (eq : x ^ i = x ^ (i + d)) (h : i ≤ k) (n : Nat) :
    x ^ (k + d * n) = x ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (k + d) = x ^ k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_right_comm, pow_add _ (i+d), ← eq, pow_add]
    rw [Nat.mul_succ, ← Nat.add_assoc, pow_add _ (k + d * n), ih, ← pow_add, e]

theorem idem [Fintype A] (x : A) : IsIdempotentElem (power x) := by
  let n := Fintype.card A
  obtain ⟨i, j, h, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n+1) => x ^ i.val)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  suffices ∀ u v : Fin (n+1), u < v → x ^ u.val = x ^ v.val → IsIdempotentElem (power x) by
    rcases lt_or_gt_of_ne h with l | g
    · exact this i j l e
    · exact this j i g e.symm
  intro u v l eq
  have lt : u.val < v.val := l
  have bound : v.val ≤ n := Nat.le_of_lt_succ v.isLt
  have start : u.val ≤ n.factorial :=
    (Nat.le_trans (Nat.le_of_lt lt) bound).trans (Nat.self_le_factorial _)
  let d := v.val - u.val
  have step : x ^ u.val = x ^ (u.val + d) := by rw [Nat.add_sub_of_le lt.le]; exact eq
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans bound)
  have r := repeat_at x step start m
  rw [← show n.factorial = d*m from hm] at r
  exact (pow_add x n.factorial n.factorial).symm.trans r

theorem unique (x : A) {i j : Nat} (hi : 0 < i) (hj : 0 < j)
    (a : IsIdempotentElem (x ^ i)) (b : IsIdempotentElem (x ^ j)) : x ^ i = x ^ j := by
  rw [← a.pow_eq hj.ne', ← b.pow_eq hi.ne', ← pow_mul, ← pow_mul, Nat.mul_comm i j]

theorem natural [Fintype A] [Fintype B] (f : A →* B) (x : A) :
    f (power x) = power (f x) := by
  have h : IsIdempotentElem (f (power x)) :=
    (map_mul f _ _).symm.trans (congrArg f (idem x))
  unfold power at h ⊢
  rw [map_pow] at h ⊢
  exact unique _ (Nat.factorial_pos _) (Nat.factorial_pos _) h (idem _)

end FinitePower
