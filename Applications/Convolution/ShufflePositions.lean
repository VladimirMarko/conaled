import Applications.Convolution.Shuffle
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin

/-! Position subsets and length aggregation of shuffle convolution.
The subset aggregation proof comes from the retained #686 JetsPositions experiment.
No equality on letters or commutativity of coefficient multiplication is required. -/

namespace Convolution.Shuffle

open scoped BigOperators

variable {α : Type*}

/-- The color at each output position, including repeated letters. -/
def position (w : List α) (c : Coloring Bool w) : Fin w.length → Bool :=
  match w, c with
  | [], _ => Fin.elim0
  | _ :: w, (b, bs) => Fin.cases b (position w bs)

/-- Reconstruct a recursive coloring from its position function. -/
def fromPositions (w : List α) (f : Fin w.length → Bool) : Coloring Bool w :=
  match w with
  | [] => PUnit.unit
  | _ :: w => (f 0, fromPositions w (fun i => f i.succ))

theorem fromPositions_position (w : List α) (c : Coloring Bool w) : fromPositions w (position w c) = c := by
  induction w with
  | nil => cases c; rfl
  | cons a w ih =>
    rcases c with ⟨b, bs⟩
    simp [fromPositions, position, ih]
    rfl

theorem position_fromPositions (w : List α) (f : Fin w.length → Bool) : position w (fromPositions w f) = f := by
  induction w with
  | nil => funext i; exact Fin.elim0 i
  | cons a w ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [position, fromPositions] using congrFun (ih (fun i => f i.succ)) j

/-- Recursive colorings retain exactly one Boolean choice per position. -/
def positionEquiv (w : List α) : Coloring Bool w ≃ (Fin w.length → Bool) where
  toFun := position w
  invFun := fromPositions w
  left_inv := fromPositions_position w
  right_inv := position_fromPositions w

/-- A subset records precisely the positions colored true. -/
def boolFinsetEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun f := Finset.univ.filter (fun i => f i = true)
  invFun s i := decide (i ∈ s)
  left_inv f := by funext i; simp
  right_inv s := by ext i; simp

/-- True selects the right factor; false selects the complement. -/
def coloringSubsetEquiv (w : List α) : Coloring Bool w ≃ Finset (Fin w.length) :=
  (positionEquiv w).trans (boolFinsetEquiv w.length)

theorem subword_true_length_sum (w : List α) (c : Coloring Bool w) :
    (subword true w c).length = ∑ i : Fin w.length, if position w c i = true then 1 else 0 := by
  induction w with
  | nil => simp [subword]
  | cons a w ih =>
    rcases c with ⟨b, bs⟩
    cases b <;> simp [subword, position, Fin.sum_univ_succ, Nat.add_comm] <;> exact ih bs

/-- The right subword has one letter per selected position. -/
theorem subword_true_length (w : List α) (c : Coloring Bool w) :
    (subword true w c).length = (coloringSubsetEquiv w c).card := by
  rw [subword_true_length_sum]
  simp [coloringSubsetEquiv, positionEquiv, boolFinsetEquiv]

theorem subword_lengths_add (w : List α) (c : Coloring Bool w) :
    (subword false w c).length + (subword true w c).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases c with ⟨b, bs⟩
    cases b <;> simp [subword, ← ih bs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The left subword consists of the complementary positions. -/
theorem subword_false_length (w : List α) (c : Coloring Bool w) :
    (subword false w c).length = w.length - (coloringSubsetEquiv w c).card := by
  have h := subword_lengths_add w c
  rw [subword_true_length] at h
  omega

/-- Binomial coefficients count position subsets, without dividing by factorials. -/
theorem subset_binomial {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, f (n - s.card) * g s.card) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * (f (n - k) * g k) := by
  rw [Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro k _
  simpa [nsmul_eq_mul] using
    Finset.sum_powersetCard k (Finset.univ : Finset (Fin n)) (fun j => f (n - j) * g j)

/-- Reindex the actual shuffle witnesses by their selected positions. -/
theorem convolution_subsets {R : Type*} [Semiring R] (f g : ℕ → R) (w : List α) :
    convolution (fun u => f u.length) (fun u => g u.length) w =
      ∑ s ∈ (Finset.univ : Finset (Fin w.length)).powerset,
        f (w.length - s.card) * g s.card := by
  change (∑ c : Coloring Bool w, f (subword false w c).length * g (subword true w c).length) = _
  rw [Fintype.sum_equiv (coloringSubsetEquiv w) _
    (fun s => f (w.length - s.card) * g s.card)
    (fun c => by rw [subword_false_length, subword_true_length])]
  simp

/-- Length-dependent shuffle coefficients multiply by ordered binomial convolution. -/
theorem convolution_length {R : Type*} [Semiring R] (f g : ℕ → R) (w : List α) :
    convolution (fun u => f u.length) (fun u => g u.length) w =
      ∑ k ∈ Finset.range (w.length + 1),
        (w.length.choose k : R) * (f (w.length - k) * g k) := by
  rw [convolution_subsets, subset_binomial]

end Convolution.Shuffle
