import SquareKit.Internal.DependentJudgments.ReferencePath

namespace Passage
open SquareKit SquareKit.Internal.DependentJudgments.Contextual
open SquareKit.Internal.DependentJudgments.Contextual.Reference

structure Chart (Point Label : Type) where
  src : Label → Point
  dst : Label → Point

variable {P L : Type}

namespace Chart
variable (c : Chart P L)

inductive Connects : P → List L → P → Prop where
  | nil (i) : Connects i [] i
  | cons {a rest j} : Connects (c.dst a) rest j → Connects (c.src a) (a :: rest) j

variable {i j : P} {word rest : List L} {a : L}
theorem nil_iff : c.Connects i [] j ↔ i = j := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil _

theorem cons_iff : c.Connects i (a :: rest) j ↔ i = c.src a ∧ c.Connects (c.dst a) rest j := by
  constructor
  · intro h
    cases h with | cons e => exact ⟨rfl, e⟩
  · rintro ⟨rfl, h⟩
    exact .cons h

def finish [DecidableEq P] (i : P) : List L → Option P
  | [] => some i
  | a :: rest => if i = c.src a then finish (c.dst a) rest else none

theorem finish_iff [DecidableEq P] : c.finish i word = some j ↔ c.Connects i word j := by
  induction word generalizing i with
  | nil => simp [finish, nil_iff]
  | cons a rest ih =>
    rw [finish, cons_iff]
    split <;> simp_all

end Chart

variable {V : Type} {Ξ : List (Declaration V)} {Γ A B : Expression V} {c : Chart P L}

structure Assignment (Ξ : List (Declaration V)) (Γ A B : Expression V) (c : Chart P L) where
  atPoint : P → Expression V
  edge : L → Expression V
  family : Derives Ξ (.has (.ty (extend Γ A)) B)
  point : ∀ i, Derives Ξ (.has (.tm Γ A) (atPoint i))
  path : ∀ a, Derives Ξ (.has (.tm Γ (identity A (atPoint (c.src a)) (atPoint (c.dst a)))) (edge a))

namespace Assignment
variable (d : Assignment Ξ Γ A B c)
def fiber (i : P) := subTy B (sectionSub Γ A (d.atPoint i))

def expand (u : Expression V) (word : List L) :=
  word.foldl (fun t a => transport Γ A B (d.atPoint (c.src a)) (d.atPoint (c.dst a)) (d.edge a) t) u

theorem expand_append (u : Expression V) (w z : List L) :
    d.expand u (w ++ z) = d.expand (d.expand u w) z :=
  List.foldl_append

noncomputable def derive {i j : P} {u : Expression V} (word : List L)
    (h : c.Connects i word j) (hu : Derives Ξ (.has (.tm Γ (d.fiber i)) u)) :
    Derives Ξ (.has (.tm Γ (d.fiber j)) (d.expand u word)) :=
  match word with
  | [] => (c.nil_iff.mp h) ▸ hu
  | a :: rest =>
    let e := c.cons_iff.mp h
    derive rest e.2 (d.family.transport (d.point _) (d.point _) (d.path a)
      (u := u) (e.1 ▸ hu))
end Assignment
end Passage
