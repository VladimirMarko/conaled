import LiftRecipe
import Compare

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Equation FirstOrderCompiler.Equation.Cartesian

def togetherSeeds : Term.Sub P [.base, .base, .base] [.base] :=
  let x : R := .var .here
  Term.Sub.pair (Term.Sub.pair (Term.Sub.pair Term.Sub.terminal x) x) x

def reassociate : Cert equations (extract requestTri) tri :=
  let x : R := .var .here
  let l := joinTerm (joinTerm x x) x
  let r := joinTerm x (joinTerm x x)
  one (.use l r (.prim .body (.prim (.call blue) (.pair (.var .here) .unit))))
    (replace (zero (.law (A := equations) true)) togetherSeeds)

theorem association_trace : used reassociate = [true] := rfl

#eval used reassociate
end Capability

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler

theorem exchange_triple (x y : Word) (t : user_Term) (s : Tail) (z : StackOf s) :
    installed (extract requestTri) appendWord user_taggedOps x y t s z =
      installed tri appendWord user_taggedOps x y t s z := by
  apply exchange reassociate
  intro b i ρ
  cases i
  · exact List.append_nil ρ.2
  · exact List.append_assoc ρ.1.1.2 ρ.1.2 ρ.2

theorem certified_capture (x y : Word) (s : Tail) (z : StackOf s) :
    installed (extract requestTri) appendWord user_taggedOps x y user_capture s z =
      (appendWord (triple y) (triple x), z) :=
  (exchange_triple x y user_capture s z).trans (nested x y s z)
end Capability
