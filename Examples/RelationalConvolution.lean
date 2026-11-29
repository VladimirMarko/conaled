import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Relational associativity does not preserve multiplicity

This is the eight-element example in
`docs/research/generalized-convolution-and-closure.md`. The proved hypotheses
are relational associativity, a two-sided identity, weak source/target
compatibility, and a positive additive degree. Full locality is false.
-/

namespace Examples.RelationalConvolution

open scoped BigOperators

inductive Element
  | e | a | b | c | p | q | r | z
  deriving DecidableEq

open Element

instance : Fintype Element :=
  ⟨{e, a, b, c, p, q, r, z}, by intro x; cases x <;> simp⟩

/-- A set-valued product records possible outputs, with no multiplicity. -/
def product : Element → Element → Finset Element
  | e, y => {y}
  | x, e => {x}
  | a, b => {p, q}
  | p, c => {z}
  | q, c => {z}
  | b, c => {r}
  | a, r => {z}
  | _, _ => ∅

def Rel (x y w : Element) : Prop := w ∈ product x y

instance (x y w : Element) : Decidable (Rel x y w) :=
  inferInstanceAs (Decidable (w ∈ product x y))

theorem identity_left (x y : Element) : Rel e x y ↔ y = x := by
  simp [Rel, product]

theorem identity_right (x y : Element) : Rel x e y ↔ y = x := by
  cases x <;> simp [Rel, product]

set_option maxRecDepth 2048 in
/-- Both bracketings have the same possible results for every triple. -/
theorem relational_assoc : ∀ x y v w : Element,
    (∃ t, Rel x y t ∧ Rel t v w) ↔ (∃ t, Rel y v t ∧ Rel x t w) := by
  decide

def source (_ : Element) : Element := e
def target (_ : Element) : Element := e

theorem source_identity (x : Element) : product (source x) x = {x} := rfl

theorem target_identity (x : Element) : product x (target x) = {x} := by
  cases x <;> rfl

theorem weak_compatibility (x y w : Element) (_ : Rel x y w) :
    target x = source y := rfl

/-- Equality of source and target does not imply existence of a composite. -/
theorem not_local : target a = source a ∧ product a a = ∅ := ⟨rfl, rfl⟩

def degree : Element → ℕ
  | e => 0
  | a | b | c => 1
  | p | q | r => 2
  | z => 3

theorem degree_zero_iff : ∀ x, degree x = 0 ↔ x = e := by decide

theorem degree_add : ∀ x y w, Rel x y w → degree w = degree x + degree y := by
  decide

/-- Natural-number convolution counts each relational factorization once. -/
def convolution (f g : Element → ℕ) (w : Element) : ℕ :=
  ∑ x, ∑ y, if Rel x y w then f x * g y else 0

def delta (x : Element) : Element → ℕ := fun y => if y = x then 1 else 0

/-- The intermediates `p` and `q` each contribute one. -/
theorem left_count :
    convolution (convolution (delta a) (delta b)) (delta c) z = 2 := by decide

/-- The only intermediate on this side is `r`. -/
theorem right_count :
    convolution (delta a) (convolution (delta b) (delta c)) z = 1 := by decide

theorem not_convolution_assoc :
    ¬ ∀ f g h w, convolution (convolution f g) h w = convolution f (convolution g h) w := by
  intro h
  have hcount := h (delta a) (delta b) (delta c) z
  rw [left_count, right_count] at hcount
  exact (by decide : (2 : ℕ) ≠ 1) hcount

/-- Fixed ordered factors still have different numbers of iterated witnesses. -/
theorem left_witness_count :
    Fintype.card {t // Rel a b t ∧ Rel t c z} = 2 := by decide

theorem right_witness_count :
    Fintype.card {t // Rel b c t ∧ Rel a t z} = 1 := by decide

theorem no_reassociation :
    ¬ Nonempty ({t // Rel a b t ∧ Rel t c z} ≃ {t // Rel b c t ∧ Rel a t z}) := by
  rintro ⟨h⟩
  have hcount := Fintype.card_congr h
  rw [left_witness_count, right_witness_count] at hcount
  exact (by decide : (2 : ℕ) ≠ 1) hcount

/-- Erasure keeps only the existence of a compatible pair. -/
def recognition (P Q : Element → Prop) (w : Element) : Prop :=
  ∃ x y, Rel x y w ∧ P x ∧ Q y

theorem recognition_assoc (P Q S : Element → Prop) (w : Element) :
    recognition (recognition P Q) S w ↔ recognition P (recognition Q S) w := by
  constructor
  · rintro ⟨xy, v, hxyv, ⟨x, y, hxy, hx, hy⟩, hv⟩
    obtain ⟨yv, hyv, hx_yv⟩ := (relational_assoc x y v w).mp ⟨xy, hxy, hxyv⟩
    exact ⟨x, yv, hx_yv, hx, y, v, hyv, hy, hv⟩
  · rintro ⟨x, yv, hx_yv, hx, y, v, hyv, hy, hv⟩
    obtain ⟨xy, hxy, hxyv⟩ := (relational_assoc x y v w).mpr ⟨yv, hyv, hx_yv⟩
    exact ⟨xy, v, hxyv, ⟨x, y, hxy, hx, hy⟩, hv⟩

end Examples.RelationalConvolution
