import SquareKit.FirstOrderCompleteness
import Install

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler

def installed {A : Type} (p : R) (f : A → A → A) (d : Ops user_profile A)
    (x y : A) (t : user_Term) (s : Tail) (z : StackMachine.Stack A s) :=
  StackMachine.run (supply f d)
    ((compile (StackMachine.target _ (supply f d)) (emit (asHandler p) t)).code s)
    (((), x, y), z)

theorem exchange {A I : Type} {p q : R} {E : I → Equation (Prim user_profile)}
    (proof : Equation.Cartesian.Cert E p q) (f : A → A → A) (d : Ops user_profile A)
    (valid : ∀ (b : A → A) i, Equation.Holds (meaning f d b) (E i))
    (x y : A) (t : user_Term) (s : Tail) (z : StackMachine.Stack A s) :
    installed p f d x y t s z = installed q f d x y t s z :=
  (compiled p f d (asHandler q A f d)
    (fun seed b => Equation.sound _ (valid b) proof ((), seed)) x y t s z).trans
    (compiled q f d _ (fun _ _ => rfl) x y t s z).symm

end Capability
