import Dissection
import SquareKit.FiniteSums
import Mathlib.SetTheory.Cardinal.Finite

/-! Count actual cuts before interpreting the count in a coefficient ring. -/
namespace Dissection
open Applications.Parallel Polynomial

variable (A : Type) [Finite A]

private theorem finite_data (s : Shape) : Finite (s.Data A) := by
  induction s with
  | empty => exact inferInstanceAs (Finite PUnit)
  | leaf => assumption
  | prod s t hs ht => exact inferInstanceAs (Finite (s.Data A × t.Data A))

private theorem finite_cut (B : Type) [Finite B] (s : Shape) : Finite (Cut s A B) := by
  induction s with
  | empty => exact inferInstanceAs (Finite Empty)
  | leaf => exact inferInstanceAs (Finite Unit)
  | prod s t hs ht =>
    have := finite_data A s
    have := finite_data B t
    rw [Cut]
    infer_instance

attribute [local instance] finite_data finite_cut

omit [Finite A] in
theorem count_data (s : Shape) : Nat.card (s.Data A) = Nat.card A ^ s.size := by
  induction s with
  | empty => simp [Shape.Data, Shape.size]
  | leaf => simp [Shape.Data, Shape.size]
  | prod s t hs ht => simp [Shape.Data, Shape.size, Nat.card_prod, hs, ht, pow_add]

theorem count_cut (s : Shape) {R : Type} [CommSemiring R] :
    (Nat.card (Cut s A A) : R) =
      (derivative ((X : R[X]) ^ s.size)).eval (Nat.card A : R) := by
  induction s with
  | empty => simp [Cut, Shape.size]
  | leaf => simp [Cut, Shape.size]
  | prod s t hs ht =>
    rw [Cut, Nat.card_sum, Nat.card_prod, Nat.card_prod]
    simp [Shape.size, pow_add, derivative_mul, count_data, hs, ht]

/-- One shape for each degree, with no constraint on association. -/
theorem geometric (n : ℕ) (s : Fin (n+1) → Shape) (size : ∀ i, (s i).size = i.val) :
    (Nat.card (Σ i, Cut (s i) A A) : ℤ) =
      ∑ j ∈ Finset.range n, (j + 1 : ℤ) * (Nat.card A : ℤ) ^ j := by
  rw [← SquareKit.FiniteSums.derivative_geom_eval, Nat.card_sigma, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range, derivative_sum, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by rw [count_cut, size]

example : Nat.card (Cut .leaf Empty Empty) = 1 := by simp [Cut]

example : Nat.card (Cut Shape.pairShape Unit Unit) = 2 := by
  simp [Shape.pairShape, Cut, Shape.Data]

/-- Count both sides before cancellation so even equal cardinalities work. -/
theorem balance (B : Type) [Finite B] (s : Shape) :
    Nat.card B ^ s.size + Nat.card A * Nat.card (Cut s A B) =
    Nat.card A ^ s.size + Nat.card B * Nat.card (Cut s A B) := by
  have h := Nat.card_congr (step (A := A) (B := B) s)
  simpa only [In, Out, State, Nat.card_sum, Nat.card_prod, count_data] using h

example : Nat.card (Cut Shape.pairShape Unit Bool) = 3 := by
  have h := balance Unit Bool Shape.pairShape
  have n : Shape.pairShape.size = 2 := rfl
  rw [n, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := Unit)] at h
  norm_num at h
  omega

#print axioms balance
#print axioms count_cut
#print axioms geometric
end Dissection
