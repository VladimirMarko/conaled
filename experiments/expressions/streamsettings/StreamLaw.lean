import SquareKit.FirstOrderEquations
import Applications.Stack.Machine

set_option autoImplicit false
set_option warningAsError true

namespace ClockLaw
open FirstOrderCompiler

inductive Op : Ty → Ty → Type where
  | add : Op (.prod .base .base) .base
  | next : Op .base .base

abbrev pairTy := Ty.prod .base .base
abbrev Scalar := Term Op [pairTy] .base
def x : Scalar := .fst (.var .here)
def y : Scalar := .snd (.var .here)
def add (a b : Scalar) : Scalar := .prim .add (.pair a b)
def next (a : Scalar) : Scalar := .prim .next a

inductive Law where
  | shift | swap

def axiomAt : Law → Equation Op
  | .shift => .equate (add y (next x)) (next (add y x))
  | .swap => .equate (add y x) (add x y)

def edge := Equation.equate (add y (next x)) (next (add x y))

/-- Congruence under next followed by pasting, entirely inside the calculus. -/
def witness : Equation.Proof axiomAt edge :=
  Equation.two (.trans (add y (next x)) (next (add y x)) (next (add x y)))
    (Equation.zero (.law Law.shift))
    (Equation.one (.use (add y x) (add x y) (.prim .next (.var .here)))
      (Equation.zero (.law Law.swap)))

variable {A : Type}

structure Model (A : Type) where
  plus : A → A → A
  advance : A → A
  shift : ∀ u v, plus u (advance v) = advance (plus u v)
  swap : ∀ u v, plus u v = plus v u

def Model.evalOp (m : Model A) : {a b : Ty} → Op a b → Val A a → Val A b
  | _, _, .add, (u,v) => m.plus u v
  | _, _, .next, u => m.advance u

theorem Model.valid (m : Model A) : ∀ l, Equation.Holds m.evalOp (axiomAt l)
  | .shift, (_,u,v) => m.shift v u
  | .swap, (_,u,v) => m.swap v u

theorem Model.project (m : Model A) (u v : A) :
    m.plus v (m.advance u) = m.advance (m.plus u v) :=
  Equation.sound m.evalOp m.valid witness ((),u,v)

end ClockLaw
