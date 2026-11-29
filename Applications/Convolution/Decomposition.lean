import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite decomposition witnesses

An output has a finite family of witnesses, each labelled by its two ordered
factors. Different witnesses may have the same labels. A factor-preserving
bijection of iterated families suffices for equality of weighted sums.

The reassociation data below assert no pentagon or witness-level monoidal
coherence. Those are additional obligations for a coherent witness calculus.
-/

namespace Convolution

universe u v w z r s

/-- Finiteness concerns the entire family over an output, including all labels. -/
structure Decomposition (M : Type u) where
  Witness : M → Type v
  [fintype : ∀ x, Fintype (Witness x)]
  left : {x : M} → Witness x → M
  right : {x : M} → Witness x → M

attribute [instance] Decomposition.fintype

namespace Decomposition

open scoped BigOperators

variable {M : Type u} (D : Decomposition.{u, v} M)

abbrev LeftIterated (x : M) := Σ d : D.Witness x, D.Witness (D.left d)
abbrev RightIterated (x : M) := Σ d : D.Witness x, D.Witness (D.right d)

def leftFactors {x : M} (d : D.LeftIterated x) : M × M × M :=
  (D.left d.2, D.right d.2, D.right d.1)

def rightFactors {x : M} (d : D.RightIterated x) : M × M × M :=
  (D.left d.1, D.left d.2, D.right d.2)

/-- Primitive witness reindexing, weaker than a coherent associator. -/
structure Reassociation where
  equiv : ∀ x, D.LeftIterated x ≃ D.RightIterated x
  factors : ∀ x d, D.leftFactors d = D.rightFactors (equiv x d)

variable {R : Type r} {S : Type s} [Semiring R]

def convolution (f g : M → R) (x : M) : R :=
  ∑ d : D.Witness x, f (D.left d) * g (D.right d)

theorem convolution_assoc (a : D.Reassociation) (f g h : M → R) (x : M) :
    D.convolution (D.convolution f g) h x = D.convolution f (D.convolution g h) x := by
  simp only [convolution, Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  apply Fintype.sum_equiv (a.equiv x)
  intro d
  have hf := a.factors x d
  simp only [leftFactors, rightFactors, Prod.mk.injEq] at hf
  rw [hf.1, hf.2.1, hf.2.2, mul_assoc]

@[simp] theorem zero_left (f : M → R) (x : M) :
    D.convolution (fun _ => 0) f x = 0 := by simp [convolution]

@[simp] theorem zero_right (f : M → R) (x : M) :
    D.convolution f (fun _ => 0) x = 0 := by simp [convolution]

theorem add_left (f g h : M → R) (x : M) :
    D.convolution (fun y => f y + g y) h x =
      D.convolution f h x + D.convolution g h x := by
  simp [convolution, add_mul, Finset.sum_add_distrib]

theorem add_right (f g h : M → R) (x : M) :
    D.convolution f (fun y => g y + h y) x =
      D.convolution f g x + D.convolution f h x := by
  simp [convolution, mul_add, Finset.sum_add_distrib]

theorem map_convolution [Semiring S] (φ : R →+* S) (f g : M → R) (x : M) :
    φ (D.convolution f g x) =
      D.convolution (fun y => φ (f y)) (fun y => φ (g y)) x := by
  simp [convolution]

/-- A unit may be supported on several labels, as for category identities.
Each output has exactly one witness with a unit left factor and exactly one
with a unit right factor; the other factor is that output. -/
structure UnitData where
  isUnit : M → Prop
  [decidable : DecidablePred isUnit]
  left : ∀ x, D.Witness x
  right : ∀ x, D.Witness x
  left_isUnit : ∀ x, isUnit (D.left (left x))
  left_factor : ∀ x, D.right (left x) = x
  left_unique : ∀ x d, isUnit (D.left d) → d = left x
  right_isUnit : ∀ x, isUnit (D.right (right x))
  right_factor : ∀ x, D.left (right x) = x
  right_unique : ∀ x d, isUnit (D.right d) → d = right x

attribute [instance] UnitData.decidable

variable {D}

def UnitData.coeff (U : D.UnitData) : M → R :=
  fun x => if U.isUnit x then 1 else 0

theorem UnitData.unit_left (U : D.UnitData) (f : M → R) (x : M) :
    D.convolution U.coeff f x = f x := by
  classical
  unfold convolution
  rw [Finset.sum_eq_single (U.left x)]
  · simp [UnitData.coeff, U.left_isUnit, U.left_factor]
  · intro d _ hd
    have hn : ¬ U.isUnit (D.left d) := fun h => hd (U.left_unique x d h)
    simp [UnitData.coeff, hn]
  · simp

theorem UnitData.unit_right (U : D.UnitData) (f : M → R) (x : M) :
    D.convolution f U.coeff x = f x := by
  classical
  unfold convolution
  rw [Finset.sum_eq_single (U.right x)]
  · simp [UnitData.coeff, U.right_isUnit, U.right_factor]
  · intro d _ hd
    have hn : ¬ U.isUnit (D.right d) := fun h => hd (U.right_unique x d h)
    simp [UnitData.coeff, hn]
  · simp

variable (D)

/-- Existence forgets the identity and multiplicity of decomposition witnesses. -/
def recognition (P Q : M → Prop) (x : M) : Prop :=
  ∃ d : D.Witness x, P (D.left d) ∧ Q (D.right d)

/-- A finite Boolean observation of the same existence predicate. -/
def recognizes (p q : M → Bool) (x : M) : Bool :=
  decide (∃ d : D.Witness x, p (D.left d) = true ∧ q (D.right d) = true)

@[simp] theorem recognizes_eq_true (p q : M → Bool) (x : M) :
    D.recognizes p q x = true ↔
      D.recognition (fun y => p y = true) (fun y => q y = true) x := by
  simp [recognizes, recognition]

theorem nat_support_convolution (f g : M → ℕ) (x : M) :
    D.convolution f g x ≠ 0 ↔ D.recognition (fun y => f y ≠ 0) (fun y => g y ≠ 0) x := by
  simp [convolution, recognition, Finset.sum_eq_zero_iff, not_forall]

/-- The type of composite parses retains both a decomposition and its two parses. -/
abbrev Product (P : M → Type w) (Q : M → Type z) (x : M) :=
  Σ d : D.Witness x, P (D.left d) × Q (D.right d)

theorem nonempty_product (P : M → Type w) (Q : M → Type z) (x : M) :
    Nonempty (D.Product P Q x) ↔
      D.recognition (fun y => Nonempty (P y)) (fun y => Nonempty (Q y)) x := by
  simp [Product, recognition]

/-- Summing supplied parse weights needs finite parse fibers as well as finite
decomposition families. Each composite weight keeps the left-to-right order. -/
theorem weighted_product {P : M → Type w} {Q : M → Type z}
    [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)]
    (p : ∀ x, P x → R) (q : ∀ x, Q x → R) (x : M) :
    (∑ t : D.Product P Q x, p (D.left t.1) t.2.1 * q (D.right t.1) t.2.2) =
      D.convolution (fun y => ∑ t : P y, p y t) (fun y => ∑ t : Q y, q y t) x := by
  simp only [convolution, Fintype.sum_sigma, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact Finset.sum_comm

theorem card_product (P : M → Type w) (Q : M → Type z)
    [∀ x, Fintype (P x)] [∀ x, Fintype (Q x)] (x : M) :
    Fintype.card (D.Product P Q x) =
      D.convolution (fun y => Fintype.card (P y)) (fun y => Fintype.card (Q y)) x := by
  simpa using D.weighted_product (fun _ _ => (1 : ℕ)) (fun _ _ => (1 : ℕ)) x

end Decomposition
end Convolution
