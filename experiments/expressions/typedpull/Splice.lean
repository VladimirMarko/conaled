import Scalar
import SquareKit.FirstOrderSubstitution

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Pull
open FirstOrderCompiler
variable {a b : Ty} {Γ : Ctx}

abbrev Expr := Term Op

def unary (x : Expr Γ a) : Term.Sub Op [a] Γ
  | _, .here => x
  | _, .there v => nomatch v

def plug (f : Expr [a] b) (x : Expr Γ a) := Term.subst (unary x) f

theorem plug_eq (f : Expr [a] b) (x : Expr Γ a) (ρ : Val Nat (context Γ)) :
    eval denote (plug f x) ρ = eval denote f ((),eval denote x ρ) := by
  apply Term.eval_subst
  intro _ v
  cases v with
  | here => rfl
  | there u => nomatch u

end StreamBlocks.Pull
