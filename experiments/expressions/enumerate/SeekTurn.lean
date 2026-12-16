import Charge
import Focus
import Turn
namespace Capability.Involution
open AuthorText SquareKit.Author FirstOrderCompiler
open FirstOrderCompiler.Supply FirstOrderCompiler.Equation

def bound : Pool Signature := fun Γ a => (vars a Γ).map Term.var

def frames : List (Label theory) := focus theory [()] bound
  (.prim .body (.prim .join (.pair (.var .here) (tag (.var (.there .here))))) :
    Term Signature [.base,.base] .base)

def answer := (rules theory).ask (fun _ => frames) (equate long (selected user_recoveredTurn)) 2

#eval frames.length
#eval (rules theory).costs frames 2 (equate long (selected user_recoveredTurn))
#eval answer.map (rules theory).nodes
#eval answer.map ((rules theory).edges ((rules theory).explore frames 2))
#eval (answer.map used).map List.length

def selectedProof : Cartesian.Cert theory long (selected user_recoveredTurn) :=
  answer.get (by decide +kernel)

theorem picked : used selectedProof = [()] := by decide +kernel
#print axioms selectedProof
theorem selected_reverse (x y : Word) (t : user_Term) (s : Tail) (z : StackOf s) :
    installed long appendWord reverseOps x y t s z =
      installed (selected user_recoveredTurn) appendWord reverseOps x y t s z :=
  exchange selectedProof appendWord reverseOps (fun _ _ ρ => lawful_reverse ρ.2) x y t s z
end Capability.Involution
