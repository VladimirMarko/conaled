import SquareKit.Lawvere.Universal
import SquareKit.Lawvere.Action
import Mathlib.Order.Category.Lat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Lattices as orders, models of six equations, and Lawvere-theory models.
There are no nullary symbols, bounds, or distributivity equations. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.Lawvere.LatticePresentation
open CategoryTheory
universe u

inductive Symbol where
  | join | meet
  deriving DecidableEq

inductive Equation where
  | joinComm | joinAssoc | meetComm | meetAssoc | joinAbsorb | meetAbsorb
  deriving DecidableEq

abbrev Term := FinitaryTerm Symbol (fun _ => 2) (Fin 3)
def binary (s : Symbol) (a b : Term) : Term := .node s ![a, b]
def x : Term := .leaf 0
def y : Term := .leaf 1
def z : Term := .leaf 2

/-- The usual six lattice equations; idempotence is derivable. -/
abbrev presentation : Presentation where
  Symbol := Symbol
  arity _ := 2
  Equation := Equation
  variableCount _ := 3
  lhs
    | .joinComm => binary .join x y
    | .joinAssoc => binary .join (binary .join x y) z
    | .meetComm => binary .meet x y
    | .meetAssoc => binary .meet (binary .meet x y) z
    | .joinAbsorb => binary .join x (binary .meet x y)
    | .meetAbsorb => binary .meet x (binary .join x y)
  rhs
    | .joinComm => binary .join y x
    | .joinAssoc => binary .join x (binary .join y z)
    | .meetComm => binary .meet y x
    | .meetAssoc => binary .meet x (binary .meet y z)
    | .joinAbsorb => x
    | .meetAbsorb => x

/-- Direct ordered lattices supply the primitive equational interpretation. -/
def equationModel (A : Type u) [Lattice A] : presentation.EquationModel where
  Carrier := A
  operation
    | .join, a => a 0 ⊔ a 1
    | .meet, a => a 0 ⊓ a 1
  laws e a := by
    cases e <;>
      simp [presentation, binary, x, y, z,
        sup_comm, sup_assoc, inf_comm, inf_assoc]

abbrev Algebra := presentation.EquationModel

private theorem map_pair {A B : Type*} (f : A → B) (a b : A) :
    (fun i : Fin 2 => f (![a, b] i)) = ![f a, f b] := by
  funext i
  fin_cases i <;> rfl

namespace Algebra
def join (A : Algebra.{u}) (a b : A.Carrier) : A.Carrier := A.operation .join ![a, b]
def meet (A : Algebra.{u}) (a b : A.Carrier) : A.Carrier := A.operation .meet ![a, b]

theorem join_comm (A : Algebra.{u}) (a b : A.Carrier) : A.join a b = A.join b a := by
  simpa [presentation, binary, x, y, z, FinitaryTerm.fold, map_pair, join] using
    A.laws .joinComm ![a, b, a]
theorem join_assoc (A : Algebra.{u}) (a b c : A.Carrier) :
    A.join (A.join a b) c = A.join a (A.join b c) := by
  simpa [presentation, binary, x, y, z, FinitaryTerm.fold, map_pair, join] using
    A.laws .joinAssoc ![a, b, c]
theorem meet_comm (A : Algebra.{u}) (a b : A.Carrier) : A.meet a b = A.meet b a := by
  simpa [presentation, binary, x, y, z, FinitaryTerm.fold, map_pair, meet] using
    A.laws .meetComm ![a, b, a]
theorem meet_assoc (A : Algebra.{u}) (a b c : A.Carrier) :
    A.meet (A.meet a b) c = A.meet a (A.meet b c) := by
  simpa [presentation, binary, x, y, z, FinitaryTerm.fold, map_pair, meet] using
    A.laws .meetAssoc ![a, b, c]
theorem join_absorb (A : Algebra.{u}) (a b : A.Carrier) : A.join a (A.meet a b) = a := by
  simpa [presentation, binary, x, y, z, FinitaryTerm.fold, map_pair, join, meet] using
    A.laws .joinAbsorb ![a, b, a]
theorem meet_absorb (A : Algebra.{u}) (a b : A.Carrier) : A.meet a (A.join a b) = a := by
  simpa [presentation, binary, x, y, z, FinitaryTerm.fold, map_pair, join, meet] using
    A.laws .meetAbsorb ![a, b, a]

/-- Mathlib derives the partial order and lattice laws from the six equations. -/
@[instance_reducible] def lattice (A : Algebra.{u}) : Lattice A.Carrier :=
  letI : Max A.Carrier := ⟨A.join⟩
  letI : Min A.Carrier := ⟨A.meet⟩
  Lattice.mk' A.join_comm A.join_assoc A.meet_comm A.meet_assoc
    A.join_absorb A.meet_absorb

def lat (A : Algebra.{u}) : Lat.{u} := @Lat.of A.Carrier A.lattice

theorem le_iff_join (A : Algebra.{u}) (a b : A.Carrier) :
    @LE.le _ A.lattice.toLE a b ↔ A.join a b = b := Iff.rfl

/-- A useful order theorem becomes a theorem about just the equation operations. -/
theorem join_le_iff (A : Algebra.{u}) (a b c : A.Carrier) :
    A.join (A.join a b) c = c ↔ A.join a c = c ∧ A.join b c = c := by
  let := A.lattice
  exact sup_le_iff (a := a) (b := b) (c := c)
end Algebra

def toEquations : Lat.{u} ⥤ Algebra.{u} where
  obj A := equationModel A
  map f := ⟨f, by intro s a; cases s; exact f.hom.map_sup' _ _; exact f.hom.map_inf' _ _⟩

def toOrder : Algebra.{u} ⥤ Lat.{u} where
  obj := Algebra.lat
  map {A B} f :=
    letI := A.lattice
    letI := B.lattice
    Lat.ofHom
      { toFun := f.toFun
        map_sup' := by
          intro a b
          change f.toFun (A.join a b) = B.join (f.toFun a) (f.toFun b)
          simpa [Algebra.join, map_pair] using f.operation .join ![a, b]
        map_inf' := by
          intro a b
          change f.toFun (A.meet a b) = B.meet (f.toFun a) (f.toFun b)
          simpa [Algebra.meet, map_pair] using f.operation .meet ![a, b] }

/-- The order recovered from the equations is the original order. -/
def orderRoundTrip (A : Lat.{u}) : A ≅ toOrder.obj (toEquations.obj A) :=
  Lat.Iso.mk
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        change (a : A) ⊔ b = b ↔ a ≤ b
        exact sup_eq_right }

private theorem pair_eta {A : Type*} (a : Fin 2 → A) : ![a 0, a 1] = a := by
  funext i
  fin_cases i <;> rfl

/-- Recovering order and forgetting it retains both operations on the same carrier. -/
def equationRoundTrip (A : Algebra.{u}) : toEquations.obj (toOrder.obj A) ≅ A where
  hom := ⟨id, by
    intro s a
    cases s <;> change A.operation _ ![a 0, a 1] = A.operation _ a <;> rw [pair_eta]⟩
  inv := ⟨id, by
    intro s a
    cases s <;> change A.operation _ a = A.operation _ ![a 0, a 1] <;> rw [pair_eta]⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Equivalence on ordered lattices, equational models, and all lattice homomorphisms. -/
def equationEquivalence : Lat.{u} ≌ Algebra.{u} :=
  CategoryTheory.Equivalence.mk toEquations toOrder
    (NatIso.ofComponents orderRoundTrip (by intro A B f; rfl))
    (NatIso.ofComponents equationRoundTrip (by intro A B f; rfl))

def algebraEquivalence : Lat.{u} ≌ presentation.operations.Algebra.{0,u} :=
  equationEquivalence.trans presentation.equationAlgebraEquivalence

def modelEquivalence : Lat.{u} ≌ Model presentation.operations.theory (Type u) :=
  equationEquivalence.trans presentation.equationModelEquivalence

/-- A carrier-indexed action lets ordinary lattice callers retain native instances. -/
def action (A : Type u) [Lattice A] : Operations.Action presentation.operations A :=
  (equationModel A).toAlgebra.action

@[simp] theorem action_join (A : Type u) [Lattice A] (a : Fin 2 → A) :
    (action A).act (presentation.symbol .join) a = a 0 ⊔ a 1 := rfl
@[simp] theorem action_meet (A : Type u) [Lattice A] (a : Fin 2 → A) :
    (action A).act (presentation.symbol .meet) a = a 0 ⊓ a 1 := rfl

/-- Native lattice maps and equational homomorphisms have the same underlying function. -/
def homEquiv (A B : Type u) [Lattice A] [Lattice B] :
    LatticeHom A B ≃ (equationModel A ⟶ equationModel B) where
  toFun f := toEquations.map (Lat.ofHom f)
  invFun f :=
    { toFun := f.toFun
      map_sup' := by intro a b; simpa [equationModel, map_pair] using f.operation .join ![a, b]
      map_inf' := by intro a b; simpa [equationModel, map_pair] using f.operation .meet ![a, b] }
  left_inv f := by ext; rfl
  right_inv f := by apply Presentation.EquationModel.Hom.ext; rfl

@[simp] theorem homEquiv_apply (A B : Type u) [Lattice A] [Lattice B]
    (f : LatticeHom A B) (a : A) : (homEquiv A B f).toFun a = f a := rfl

@[simp] theorem homEquiv_id (A : Type u) [Lattice A] :
    homEquiv A A (LatticeHom.id A) = 𝟙 (equationModel A) := rfl

@[simp] theorem homEquiv_comp {A B C : Type u} [Lattice A] [Lattice B] [Lattice C]
    (f : LatticeHom A B) (g : LatticeHom B C) :
    homEquiv A C (g.comp f) = homEquiv A B f ≫ homEquiv B C g := rfl

end SquareKit.Lawvere.LatticePresentation
