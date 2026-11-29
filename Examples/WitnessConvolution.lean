import Applications.Convolution.Shuffle
import Applications.Languages.DecompositionBridge
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Checked clients of finite decomposition witnesses and position-sensitive shuffle. -/

namespace Examples.WitnessConvolution

open Convolution
open scoped BigOperators

variable {α : Type*}

def delta [DecidableEq α] {R : Type*} [Zero R] (u : List α) (r : R) : List α → R :=
  fun w => if w = u then r else 0

/-- Equal letters still have two different assignments to the two inputs. -/
theorem two_interleavings (a : α) :
    ∃ d₁ d₂ : Shuffle.Coloring Bool [a, a],
      d₁ ≠ d₂ ∧
      (Shuffle.subword false [a, a] d₁, Shuffle.subword true [a, a] d₁) = ([a], [a]) ∧
      (Shuffle.subword false [a, a] d₂, Shuffle.subword true [a, a] d₂) = ([a], [a]) := by
  refine ⟨(false, true, PUnit.unit), (true, false, PUnit.unit), ?_⟩
  constructor
  · intro h
    exact Bool.noConfusion (congrArg (fun d : Shuffle.Coloring Bool [a, a] => d.1) h)
  · exact ⟨rfl, rfl⟩

theorem identical_singletons [DecidableEq α] (a : α) :
    Shuffle.convolution (delta [a] 1) (delta [a] 1) [a, a] = (2 : ℕ) := by
  simp [Shuffle.convolution_cons, delta]

/-- The coefficient's nonzero test retains recognition, without distinguishing the two witnesses. -/
theorem identical_singletons_recognized [DecidableEq α] (a : α) :
    (Shuffle.decomposition α).recognizes
      (fun w => decide (w = [a])) (fun w => decide (w = [a])) [a, a] = true := by
  rw [Decomposition.recognizes_eq_true]
  have h := ((Shuffle.decomposition α).nat_support_convolution
    (delta [a] 1) (delta [a] 1) [a, a]).mp (by
      change Shuffle.convolution (delta [a] (1 : ℕ)) (delta [a] 1) [a, a] ≠ 0
      rw [identical_singletons]
      decide)
  simpa [delta, Decomposition.recognition] using h

theorem three_singletons_left :
    Shuffle.convolution
      (Shuffle.convolution (delta [()] 1) (delta [()] 1)) (delta [()] 1) [(), (), ()] =
        (6 : ℕ) := by decide

/-- The second bracketing reuses the shared associativity proof. -/
theorem three_singletons_right :
    Shuffle.convolution
      (delta [()] 1) (Shuffle.convolution (delta [()] 1) (delta [()] 1)) [(), (), ()] =
        (6 : ℕ) := by
  rw [← Shuffle.convolution_assoc, three_singletons_left]

example {R : Type*} [Semiring R] (f : List α → R) :
    Shuffle.convolution Shuffle.unit f [] = f [] := Shuffle.unit_left f []

example {R : Type*} [Semiring R] (f : List α → R) (w : List α) :
    Shuffle.convolution f Shuffle.unit w = f w := Shuffle.unit_right f w

abbrev Mat := Matrix (Fin 2) (Fin 2) ℕ
def upper : Mat := !![0, 1; 0, 0]
def lower : Mat := !![0, 0; 1, 0]

/-- Multiplicity doubles the product, while the order of its matrix factors stays visible. -/
example :
    Shuffle.convolution (delta [()] upper) (delta [()] lower) [(), ()] 0 0 = 2 := by decide

example :
    Shuffle.convolution (delta [()] lower) (delta [()] upper) [(), ()] 0 0 = 0 := by decide

/-- Integer coefficients can cancel, even though contributing decompositions exist. -/
def signedLeft : List Unit → ℤ :=
  fun w => if w = [] ∨ w = [()] then 1 else 0

def signedRight : List Unit → ℤ :=
  fun w => if w = [] then 1 else if w = [()] then -1 else 0

theorem signed_cancellation : Shuffle.convolution signedLeft signedRight [()] = 0 := by
  decide

theorem signed_recognition :
    (Shuffle.decomposition Unit).recognizes
      (fun w => decide (signedLeft w ≠ 0)) (fun w => decide (signedRight w ≠ 0)) [()] = true := by
  decide

/-- The evaluator needs no equality test on its function-valued letters. -/
example :
    (WordDecomposition.decomposition (ℕ → ℕ)).convolution
      (fun _ => (1 : ℕ)) (fun _ => 1) [id, id] = 3 := by decide

example {R : Type*} [Semiring R] (f g h : List α → R) (w : List α) :
    (WordDecomposition.decomposition α).convolution
      ((WordDecomposition.decomposition α).convolution f g) h w =
    (WordDecomposition.decomposition α).convolution f
      ((WordDecomposition.decomposition α).convolution g h) w :=
  (WordDecomposition.decomposition α).convolution_assoc
    (WordDecomposition.reassociation α) f g h w

example {R : Type*} [Semiring R] (f : List α → R) (w : List α) :
    (WordDecomposition.decomposition α).convolution
      (WordDecomposition.units α).coeff f w = f w :=
  (WordDecomposition.units α).unit_left f w

/-- Recover the native series operation at its original equality-free assumptions. -/
example {R : Type*} [Semiring R] (f g : Series α R) (w : List α) :
    (WordDecomposition.decomposition α).convolution f.coeff g.coeff w = (f * g) w :=
  WordDecomposition.convolution_eq _ _ _

/-- Infinite parse fibers are retained by the nullable and derivative equivalences. -/
example :
    (WordDecomposition.decomposition Unit).Product (fun _ => ℕ) (fun _ => ℕ) [] ≃ ℕ × ℕ :=
  WordDecomposition.nullableEquiv _ _

example (w : List Unit) :
    (WordDecomposition.decomposition Unit).Product (fun _ => ℕ) (fun _ => ℕ) (() :: w) ≃
      (ℕ × ℕ) ⊕ (WordDecomposition.decomposition Unit).Product (fun _ => ℕ) (fun _ => ℕ) w :=
  WordDecomposition.derivativeEquiv _ _ () w

def nullableParses :
    (WordDecomposition.decomposition Unit).Product (fun _ => ℕ) (fun _ => ℕ) [] :=
  (WordDecomposition.nullableEquiv _ _).symm (7, 11)

example :
    (WordDecomposition.concatEquiv _ _ [] nullableParses).leftParse = 7 ∧
      (WordDecomposition.concatEquiv _ _ [] nullableParses).rightParse = 11 := ⟨rfl, rfl⟩

example :
    letI := WordDecomposition.concatFintype (fun _ : List Unit => Fin 2)
      (fun _ => Fin 3) [(), ()]
    Fintype.card (LanguageWitnesses.Concat (fun _ : List Unit => Fin 2)
      (fun _ => Fin 3) [(), ()]) = 18 := by
  rw [WordDecomposition.card_concat]
  decide

/-- The two-word fiber keeps coefficient order, just as the shuffle fiber does. -/
example :
    (WordDecomposition.decomposition Unit).convolution
      (delta [()] upper) (delta [()] lower) [(), ()] 0 0 = 1 := by decide

example :
    (WordDecomposition.decomposition Unit).convolution
      (delta [()] lower) (delta [()] upper) [(), ()] 0 0 = 0 := by decide

end Examples.WitnessConvolution
