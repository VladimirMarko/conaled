import StreamLaw
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option warningAsError true

namespace ClockLaw
open FirstOrderCompiler StackMachine

variable {A B : Type}

/-- The additive interface is sufficient. The object theory does not require zero. -/
def additive (A : Type) [AddCommSemigroup A] (d : A) : Model A where
  plus := (· + ·)
  advance := (· + d)
  shift u v := (add_assoc u v d).symm
  swap := add_comm

abbrev R := ZMod 6
def clock := additive Nat 1
def wheel := additive R 1

def explicitWheel : Model R :=
  ⟨(· + ·), (· + 1), fun u v => (add_assoc u v 1).symm, add_comm⟩

theorem same_adapter : explicitWheel = wheel := rfl

structure Map (m : Model A) (n : Model B) (f : A → B) : Prop where
  plus : ∀ u v, f (m.plus u v) = n.plus (f u) (f v)
  advance : ∀ u, f (m.advance u) = n.advance (f u)

def residue (n : Nat) : R := n
theorem reduce : Map clock wheel residue :=
  ⟨fun u v => Nat.cast_add u v, fun u => Nat.cast_succ u⟩

theorem loss : residue 0 = residue 6 := by decide

theorem stop_fails (p : R → Bool) (h : ∀ n, p (residue n) = decide (n < 6)) : False := by
  have a := h 0
  rw [loss,h] at a
  contradiction

def lower (m : Model A) (e : Scalar) (s : List Ty) (u v : A) (z : Stack A s) :=
  run m.evalOp ((compile (target Op m.evalOp) e).code s) (((),u,v),z)

theorem compiled (m : Model A) (s : List Ty) (u v : A) (z : Stack A s) :
    lower m edge.lhs s u v z = (m.advance (m.plus u v), z) := by
  unfold lower
  refine (compile_correct m.evalOp (add y (next x)) s (((),u,v)) z).trans ?_
  exact congrArg (fun w => (w,z)) (m.project u v)

/-- The same stack shape admits arbitrary private suffixes in the two settings. -/
theorem Map.transport {m : Model A} {n : Model B} {f : A → B} (h : Map m n f)
    (s : List Ty) (u v : A) (z : Stack A s) (w : Stack B s) :
    lower n edge.lhs s (f u) (f v) w = (f (lower m edge.lhs s u v z).1,w) := by
  rw [compiled,compiled]
  simp only [h.advance,h.plus]

end ClockLaw
