import Unary

namespace Capability.Partial
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation

def dead : Recipe user_profile := .fst (.pair old needs)

theorem mentioned : Support.literal allowed dead = none := rfl

theorem eliminated : Support.reduce allowed dead = some code := rfl

theorem independent : Support.Independent allowed dead :=
  (Support.check_iff allowed dead).mp rfl

def ignores : Recipe user_profile := .prim .join (.pair old needs)

theorem retained : Support.reduce allowed ignores = none := rfl

theorem ignores_at (A : Type) (d : Ops user_profile A) (s : A) (b : A → A) :
    asHandler ignores A (fun x _ => x) d s b =
      tag A (fun x _ => x) (ops A (fun x => d blue (fun _ => x))) s b := by
  change b (d blue _) = b (d blue _)
  congr 2
  funext i
  exact congrArg (fun j => unpack 1 (s,()) j) (Subsingleton.elim _ 0)

theorem sensitive : ¬ Support.Independent allowed ignores := by
  intro h
  have e := (Support.complete allowed ignores).mpr h
  rw [retained] at e
  contradiction

def ignoredBinder : Recipe user_profile := .letE needs (.var (.there .here))

example : Support.literal allowed ignoredBinder = none := rfl
example : Support.check allowed ignoredBinder = true := rfl

/-- A restricted body is safe on an admitted argument, but substituting
a missing operation in a used slot can still make admission fail. -/
example : Support.check allowed (Interpretation.plug ignoredBinder needs) = false := rfl

def both : Term (Prim user_profile) [.base] (.prod .base .base) := .pair old needs
def left : Term (Prim user_profile) [.prod .base .base] .base := .fst (.var .here)

example : Support.check allowed both = false := rfl
example : Support.check allowed (Interpretation.plug left both) = true := rfl

end Capability.Partial
