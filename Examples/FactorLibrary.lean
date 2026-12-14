import Examples.FreeAlgebraLibrary
import Mathlib.Data.List.Infix

/-! Keep a finite, factor-closed list of words. Collapse all other
words to zero. The empty word is allowed as an extra element. -/
namespace FactorModel

structure Window (X : Type) where
  words : List (List X)
  left : ∀ {u v}, u ++ v ∈ words → u ∈ words
  right : ∀ {u v}, u ++ v ∈ words → v ∈ words

inductive Cell (w : Window X) where
  | zero
  | hit (u : List X) (h : u ∈ w.words)
  deriving DecidableEq

variable [DecidableEq X] (w : Window X)

def project (u : List X) : Cell w :=
  if h : u ∈ w.words then .hit u h else .zero

instance : Mul (Cell w) where
  mul
    | .hit u _, .hit v _ => project w (u ++ v)
    | _, _ => .zero

theorem left_mul (u v : List X) (hv : v ∈ w.words) :
    project w u * .hit v hv = project w (u ++ v) := by
  unfold project
  split
  · rfl
  next h => rw [dite_eq_right (mt w.left h)]; rfl

theorem right_mul (u v : List X) (hu : u ∈ w.words) :
    Cell.hit (w := w) u hu * project w v = project w (u ++ v) := by
  unfold project
  split
  · rfl
  next h => rw [dite_eq_right (mt w.right h)]; rfl

theorem product (u v : List X) :
    project w (u ++ v) = project w u * project w v := by
  by_cases hv : v ∈ w.words
  · rw [← left_mul w u v hv, show project w v = .hit v hv by exact dite_eq_left hv]
  · rw [show project w v = .zero by exact dite_eq_right hv]
    rw [show project w (u ++ v) = .zero by exact dite_eq_right (mt w.right hv)]
    cases project w u <;> rfl

instance : Semigroup (Cell w) where
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> try rfl
    · change project w (_ ++ _) * .zero = _
      cases project w _ <;> rfl
    · rename_i u hu v hv z hz
      exact (left_mul w (u ++ v) z hz).trans
        ((congrArg (project w) (List.append_assoc u v z)).trans (right_mul w u (v ++ z) hu).symm)

def states := Cell.zero (w := w) :: w.words.map (project w)

theorem cover (x : Cell w) : x ∈ states w := by
  cases x with
  | zero => exact .head _
  | hit u h => exact .tail _ (List.mem_map.mpr ⟨u, h, dite_eq_left h⟩)

def factors (s : List X) := s.tails.flatMap List.inits

omit [DecidableEq X] in
theorem mem_factors (s u : List X) : u ∈ factors s ↔ u <:+: s := by
  simp only [factors, List.mem_flatMap, List.mem_tails, List.mem_inits, List.infix_iff_prefix_suffix]
  exact exists_congr (fun _ => and_comm)

def window (s : List X) : Window X where
  words := factors s
  left h := (mem_factors _ _).mpr
    (List.infix_append_left.trans ((mem_factors _ _).mp h))
  right h := (mem_factors _ _).mpr
    (List.infix_append_right.trans ((mem_factors _ _).mp h))

theorem size (s : List X) :
    2 * (states (window s)).length = (s.length + 1) * (s.length + 2) + 2 := by
  have h : 2 * (factors s).length = (s.length + 1) * (s.length + 2) := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      simp only [factors, List.tails_cons, List.flatMap_cons, List.length_append,
        List.length_inits, List.length_cons] at *
      rw [Nat.mul_add, ih, ← Nat.add_mul, Nat.mul_comm]
      congr 1
      omega
  simp only [states, List.length_cons, List.length_map, window]
  omega

end FactorModel

namespace FactorModel

def spell (p : FreeSemigroup X) : List X := p.head :: p.tail

theorem spell_injective : Function.Injective (spell (X := X)) := by
  intro u v
  cases u; cases v
  simp [spell]

theorem reflect [DecidableEq X] (w : Window X) {s t : List X}
    (hs : s ∈ w.words) (h : project w s = project w t) : s = t := by
  unfold project at h
  rw [dite_eq_left hs] at h
  split at h
  · exact Cell.hit.inj h
  · contradiction

end FactorModel

/-! Explicit variable and operation parameters for expression authors. -/
namespace SquareKit.Author
open FactorModel

abbrev Enumeration (A : Type) := List A
def Covers (A : Type) (es : Enumeration A) : Prop := ∀ a, a ∈ es
abbrev FactorsOf (X : Type) (s : NonemptyWord X) := Cell (window (spell s))
abbrev factorTest (X : Type) (eq : EqualityTest X) (s : NonemptyWord X) :
    EqualityTest (FactorsOf X s) :=
  let _ := eq
  inferInstance

variable (X : Type) (eq : EqualityTest X) (s : NonemptyWord X)
include eq

def factorList (eq : EqualityTest X) (s : NonemptyWord X) : Enumeration (FactorsOf X s) :=
  let _ := eq
  states _

theorem coverage : Covers (FactorsOf X s) (factorList X eq s) :=
  let _ := eq
  cover _

def factorProduct (eq : EqualityTest X) (s : NonemptyWord X) (u v : FactorsOf X s) :
    FactorsOf X s :=
  let _ := eq
  u * v

theorem associative (u v z : FactorsOf X s) :
    factorProduct X eq s (factorProduct X eq s u v) z =
      factorProduct X eq s u (factorProduct X eq s v z) :=
  let _ := eq
  mul_assoc u v z

def factorMap (eq : EqualityTest X) (s : NonemptyWord X) (w : NonemptyWord X) : FactorsOf X s :=
  let _ := eq
  project _ (spell w)

theorem preserves (u v : NonemptyWord X) :
    factorMap X eq s (glue X u v) = factorProduct X eq s (factorMap X eq s u) (factorMap X eq s v) :=
  let _ := eq
  product (window (spell s)) (spell u) (spell v)

theorem reflects (t : NonemptyWord X) (h : factorMap X eq s s = factorMap X eq s t) : s = t :=
  let _ := eq
  spell_injective (FactorModel.reflect (window (spell s))
    ((mem_factors _ _).mpr (List.infix_refl _)) h)

end SquareKit.Author
