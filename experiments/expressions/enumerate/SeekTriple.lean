import Charge
import Focus
import Triple
namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler
open FirstOrderCompiler.Supply FirstOrderCompiler.Equation

def bound : Pool P := fun Γ a => (vars a Γ).map Term.var

def frames : List (Label equations) := focus equations [false,true] bound
  (.prim .body (.prim (.call blue) (.pair (.var .here) .unit)) : Term P [.base,.base] .base)

def answer := (rules equations).ask (fun _ => frames) (equate (extract requestTri) tri) 3

#eval frames.length
#eval (rules equations).costs frames 3 (equate (extract requestTri) tri)
#eval answer.map (rules equations).nodes
#eval answer.map ((rules equations).edges ((rules equations).explore frames 3))
#eval answer.map used

def selectedProof : Cartesian.Cert equations (extract requestTri) tri :=
  answer.get (by decide +kernel)

theorem picked : used selectedProof = [true] := by decide +kernel

#print axioms selectedProof
theorem selected_triple (x y : Word) (t : user_Term) (s : Tail) (z : StackOf s) :
    installed (extract requestTri) appendWord user_taggedOps x y t s z =
      installed tri appendWord user_taggedOps x y t s z := by
  apply exchange selectedProof
  intro b i ρ
  cases i
  · exact List.append_nil ρ.2
  · exact List.append_assoc ρ.1.1.2 ρ.1.2 ρ.2
end Capability
