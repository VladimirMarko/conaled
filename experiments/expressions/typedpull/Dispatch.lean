import Loops

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull
open FirstOrderCompiler

variable {Γ : Ctx} {a : Ty}
abbrev Code := Block Op

def branch (c : Demand) (v : Expr Γ .base) (stop skip yield : Code Γ a) : Code Γ a :=
  let active := Block.branch (plug c.reject v) skip yield
  match c.live with
  | none => active
  | some b => .branch (plug b v) active stop

theorem branch_eq (c : Demand) (v : Expr Γ .base) (stop skip yield : Code Γ a)
    (ρ : V (context Γ)) :
    (branch c v stop skip yield).eval denote test ρ =
      if c.more (eval denote v ρ) then
        if c.keep (eval denote v ρ) then yield.eval denote test ρ else skip.eval denote test ρ
      else stop.eval denote test ρ := by
  cases c with
  | mk live reject =>
    cases live <;> simp [branch,Block.eval,plug_eq,Demand.more,Demand.keep,applyTo]
    all_goals split_ifs <;> simp_all

abbrev layout (s t : Ty) := Ty.prod (.prod s t) two
abbrev result (s t : Ty) := Ty.prod (.prod .base two) (layout s t)
abbrev Bound (s t : Ty) := [Ty.base,layout s t]

variable {s t : Ty}

def save (z : Private s t) : V (layout s t) :=
  ((z.left,z.right),match z.held with | none => (0,0) | some n => (1,n))

def prior (s t : Ty) : Expr (Bound s t) (layout s t) := .var (.there .here)
def top : Expr (Bound s t) .base := .var .here

def send (tag : Nat) (v : Expr (Bound s t) two)
    (l : Expr (Bound s t) s) (r : Expr (Bound s t) t)
    (h : Expr (Bound s t) two) : Code (Bound s t) (result s t) :=
  .give (.pair (.pair (num tag) v) (.pair (.pair l r) h))

def empty {Γ : Ctx} : Expr Γ two := .pair (num 0) (num 0)

def stop (s t : Ty) : Code (Bound s t) (result s t) :=
  .give (.pair (.pair (num 0) empty) (prior s t))

end StreamBlocks.Pull
