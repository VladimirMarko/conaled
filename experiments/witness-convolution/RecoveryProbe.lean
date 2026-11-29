import Applications.Convolution.Decomposition
import Applications.Convolution.Shuffle
import Applications.Convolution.Finite
import Applications.Languages.Witnesses

/-! Isolated implementation-assessor probes, not adopted source or acceptance. -/

namespace ImplementationProbe

open Convolution
open scoped BigOperators

universe u v

def finiteDecomposition (M : Type u) [Monoid M] [Finset.HasMulAntidiagonal M] :
    Decomposition M where
  Witness x := ↥(Finset.mulAntidiagonal x)
  left d := d.1.1
  right d := d.1.2

def finiteFiberEquiv {M : Type u} [Monoid M] [Finset.HasMulAntidiagonal M] (x : M) :
    (finiteDecomposition M).Witness x ≃ {p : M × M // p.1 * p.2 = x} where
  toFun d := ⟨d.1, Finset.mem_mulAntidiagonal.mp d.2⟩
  invFun d := ⟨d.1, Finset.mem_mulAntidiagonal.mpr d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_convolution {M : Type u} [Monoid M] [Finset.HasMulAntidiagonal M]
    {R : Type v} [Semiring R] (f g : M → R) (x : M) :
    (finiteDecomposition M).convolution f g x = Convolution.Finite.convolution f g x := by
  exact Finset.sum_coe_sort (Finset.mulAntidiagonal x) (fun p => f p.1 * g p.2)

noncomputable def classicalWord (α : Type u) : Decomposition (List α) := by
  classical
  exact finiteDecomposition (FreeMonoid α)

theorem classicalWord_convolution {α : Type u} {R : Type v} [Semiring R]
    (f g : List α → R) (w : List α) :
    (classicalWord α).convolution f g w = Convolution.convolution f g w := by
  classical
  exact (finite_convolution (M := FreeMonoid α) f g w).trans
    (Convolution.word_convolution (⟨f⟩ : Series α R) ⟨g⟩ w)

/-- Avoid equality-based deduplication by reusing the native nodup proof. -/
abbrev splitAntidiagonal (α : Type u) : Finset.HasMulAntidiagonal (FreeMonoid α) where
  mulAntidiagonal w := (show Finset (List α × List α) from
    ⟨(Convolution.splits w.toList : Multiset (List α × List α)),
      Convolution.splits_nodup w.toList⟩)
  mem_mulAntidiagonal := by
    intro w p
    exact Convolution.mem_splits p.1.toList p.2.toList w.toList

def nativeWord (α : Type u) : Decomposition (List α) :=
  letI := splitAntidiagonal α
  finiteDecomposition (FreeMonoid α)

theorem nativeWord_convolution {α : Type u} {R : Type v} [Semiring R]
    (f g : List α → R) (w : List α) :
    (nativeWord α).convolution f g w = Convolution.convolution f g w := by
  let _ := splitAntidiagonal α
  calc
    (nativeWord α).convolution f g w =
        Convolution.Finite.convolution (fun u : FreeMonoid α => f u.toList)
          (fun u : FreeMonoid α => g u.toList) (FreeMonoid.ofList w) :=
      finite_convolution (M := FreeMonoid α) _ _ _
    _ = Convolution.convolution f g w := by
      rw [Convolution.convolution_splits]
      rfl

def wordConcatEquiv {α : Type u} (P Q : LanguageWitnesses.Language α) (w : List α) :
    (nativeWord α).Product P Q w ≃ LanguageWitnesses.Concat P Q w where
  toFun t := ⟨t.1.1.1, t.1.1.2, Convolution.mem_splits _ _ _ |>.mp t.1.2, t.2.1, t.2.2⟩
  invFun t := ⟨⟨(t.leftWord, t.rightWord),
    Convolution.mem_splits _ _ _ |>.mpr t.joined⟩, t.leftParse, t.rightParse⟩
  left_inv t := by cases t; rfl
  right_inv t := by cases t; rfl

def fromWitnessIso {A B : Type u} (e : LanguageWitnesses.Iso A B) : A ≃ B where
  toFun := e.forward
  invFun := e.backward
  left_inv := e.backward_forward
  right_inv := e.forward_backward

def wordNullableEquiv {α : Type u} (P Q : LanguageWitnesses.Language α) :
    (nativeWord α).Product P Q [] ≃ P [] × Q [] :=
  (wordConcatEquiv P Q []).trans (fromWitnessIso (LanguageWitnesses.nullableConcatIso P Q))

def wordDerivativeEquiv {α : Type u} (P Q : LanguageWitnesses.Language α)
    (a : α) (w : List α) :
    (nativeWord α).Product P Q (a :: w) ≃
      (P [] × Q (a :: w)) ⊕ (nativeWord α).Product (LanguageWitnesses.derivative P a) Q w :=
  (wordConcatEquiv P Q (a :: w)).trans
    ((fromWitnessIso (LanguageWitnesses.derivativeConcatIso P Q a w)).trans
      (Equiv.sumCongr (Equiv.refl _) (wordConcatEquiv _ _ w).symm))

/-- Infinite parse fibers remain legal at the witness and existence interface. -/
example :
    (nativeWord Unit).Product (fun _ => ℕ) (fun _ => ℕ) [] ≃ ℕ × ℕ :=
  wordNullableEquiv _ _

example (a : Unit) (w : List Unit) :
    (nativeWord Unit).Product (fun _ => ℕ) (fun _ => ℕ) (a :: w) ≃
      (ℕ × ℕ) ⊕ (nativeWord Unit).Product (fun _ => ℕ) (fun _ => ℕ) w :=
  wordDerivativeEquiv _ _ a w

def positions (α : Type u) : Decomposition (List α) where
  Witness w := Fin (w.length + 1)
  left {w} i := w.take i
  right {w} i := w.drop i

def positionFiberEquiv {α : Type u} (w : List α) :
    (positions α).Witness w ≃ {p : List α × List α // p.1 ++ p.2 = w} where
  toFun i := ⟨(w.take i.val, w.drop i.val), List.take_append_drop _ _⟩
  invFun p := ⟨p.1.1.length, by
    have h := congrArg List.length p.2
    simp only [List.length_append] at h
    omega⟩
  left_inv i := by
    apply Fin.ext
    simp only [List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)
  right_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨a, b⟩, h⟩
    simp only at h
    subst w
    simp

def positionWordEquiv {α : Type u} (w : List α) :
    (positions α).Witness w ≃ (nativeWord α).Witness w :=
  letI := splitAntidiagonal α
  (positionFiberEquiv w).trans (finiteFiberEquiv (M := FreeMonoid α) w).symm

/-- Facade clients need neither letter equality nor their own reassociation data. -/
example {α : Type u} {R : Type v} [Semiring R]
    (f g h : List α → R) (w : List α) :
    Shuffle.convolution (Shuffle.convolution f g) h w =
      Shuffle.convolution f (Shuffle.convolution g h) w :=
  Shuffle.convolution_assoc f g h w

theorem shuffle_cons {α : Type u} {R : Type v} [Semiring R]
    (f g : List α → R) (a : α) (w : List α) :
    Shuffle.convolution f g (a :: w) =
      Shuffle.convolution (fun u => f (a :: u)) g w +
      Shuffle.convolution f (fun v => g (a :: v)) w := by
  change (∑ d : Bool × Shuffle.Coloring Bool w,
    f (Shuffle.subword false (a :: w) d) * g (Shuffle.subword true (a :: w) d)) = _
  simp [Fintype.sum_prod_type, Shuffle.subword, Shuffle.convolution,
    Decomposition.convolution, Shuffle.decomposition, add_comm] <;> rfl

/-- This executable evaluator accepts letters that have no supplied equality test. -/
def opaqueLetterWordCount : ℕ :=
  (nativeWord (ℕ → ℕ)).convolution (fun _ => 1) (fun _ => 1) [id, id]

#eval opaqueLetterWordCount
#eval (nativeWord Unit).convolution (fun _ => (1 : ℕ)) (fun _ => 1) [(), ()]
#eval Shuffle.convolution (fun _ => (1 : ℕ)) (fun _ => 1) [(), ()]

#check @nativeWord_convolution
#check @classicalWord_convolution
#check @wordConcatEquiv
#check @wordDerivativeEquiv
#check @positionFiberEquiv
#print axioms nativeWord_convolution
#print axioms wordConcatEquiv
#print axioms wordDerivativeEquiv
#print axioms positionFiberEquiv

end ImplementationProbe
