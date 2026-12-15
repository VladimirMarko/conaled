import Applications.Parallel.HoleProduct
import Applications.Parallel.DissectionCounting

/-! Counting ordered contexts, including empty alphabets and excess orders. -/
namespace Applications.Parallel.Holes
open Polynomial Convolution.Shuffle

instance positionsFinite : (s : Shape) → Fintype (Pos s)
  | .empty => inferInstanceAs (Fintype Empty)
  | .leaf => inferInstanceAs (Fintype Unit)
  | .prod l r => by
    letI := positionsFinite l
    letI := positionsFinite r
    rw [Pos]
    infer_instance

theorem card_pos (s : Shape) : Fintype.card (Pos s) = s.size := by
  induction s with
  | empty => rfl
  | leaf => rfl
  | prod l r hl hr =>
    change Fintype.card (Pos l ⊕ Pos r) = _
    rw [Fintype.card_sum, hl, hr, Shape.size]

theorem size_erase (s : Shape) (p : Pos s) : (erase s p).size + 1 = s.size := by
  induction s with
  | empty => cases p
  | leaf => rfl
  | prod l r hl hr =>
    cases p with
    | inl p => simp only [erase, Shape.size]; have := hl p; omega
    | inr p => simp only [erase, Shape.size]; have := hr p; omega

variable (A : Type) [Finite A]

instance contextFinite (s : Shape) (n : ℕ) : Finite (Context A s n) := by
  induction n generalizing s with
  | zero => exact Finite.of_equiv _ (dataEquiv s A).symm
  | succ n ih =>
    rw [Context]
    infer_instance

theorem count (s : Shape) (n : ℕ) : Nat.card (Context A s n) =
    s.size.descFactorial n * Nat.card A ^ (s.size - n) := by
  induction n generalizing s with
  | zero => simpa using Dissection.count_data A s
  | succ n ih =>
    rw [Context, Nat.card_sigma]
    have aux (p : Pos s) : Nat.card (Context A (erase s p) n) =
        (s.size - 1).descFactorial n * Nat.card A ^ (s.size - (n+1)) := by
      have := size_erase s p
      rw [ih, show (erase s p).size = s.size - 1 by omega, Nat.sub_sub, Nat.add_comm 1]
    simp only [aux, Finset.sum_const, Finset.card_univ, card_pos, smul_eq_mul]
    cases s.size with
    | zero => simp
    | succ m => rw [Nat.succ_descFactorial_succ, Nat.succ_sub_one, mul_assoc]

theorem count_derivative (s : Shape) (n : ℕ) {R : Type} [CommSemiring R] :
    (Nat.card (Context A s n) : R) =
      (derivative^[n] ((X : R[X]) ^ s.size)).eval (Nat.card A : R) := by
  rw [count, iterate_derivative_X_pow_eq_C_mul]
  simp

theorem count_product {α : Type*} (w : List α) (l r : Shape) :
    Nat.card (Context A (.prod l r) w.length) =
      convolution (fun u => Nat.card (Context A l u.length))
        (fun u => Nat.card (Context A r u.length)) w := by
  rw [Nat.card_congr (leibniz A w l r), Parts, Nat.card_sigma]
  simp only [Nat.card_prod]
  rfl

end Applications.Parallel.Holes
