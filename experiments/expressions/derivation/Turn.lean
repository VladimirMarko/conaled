import LiftRecipe
import Reverse

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Equation FirstOrderCompiler.Equation.Cartesian

namespace Involution

def shorten : Cert theory long (selected user_recoveredTurn) :=
  let x : R := .var .here
  one (.use (tag (tag x)) x (.prim .body
    (.prim .join (.pair (.var .here) (tag (.var (.there .here)))))))
    (zero (.law (A := theory) ()))

theorem short_trace : used shorten = [()] := rfl

#eval (used shorten).length
end Involution
end Capability

namespace Capability.Involution
open AuthorText SquareKit.Author FirstOrderCompiler

theorem exchange_reverse (x y : Word) (t : user_Term) (s : Tail) (z : StackOf s) :
    installed long appendWord reverseOps x y t s z =
      installed (selected user_recoveredTurn) appendWord reverseOps x y t s z :=
  exchange shorten appendWord reverseOps (fun _ _ ρ => lawful_reverse ρ.2) x y t s z
end Capability.Involution
