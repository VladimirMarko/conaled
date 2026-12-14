import Styles
import Applications.Stack.Comparison

namespace Style
open FirstOrderCompiler

inductive Op : Ty → Ty → Type
  | setBit (b : Bool) : Op .base .base
  | stamp : Op .base .base
  | restore : Op (.prod .base .base) .base

variable {A : Type}

def meaning (write : Bool → A → A) (draw : A → A) (close : A → A → A) :
    {a b : Ty} → Op a b → Val A a → Val A b
  | _, _, .setBit b, d => write b d
  | _, _, .stamp, d => draw d
  | _, _, .restore, d => close d.1 d.2

def lower : Edit → {Γ : Ctx} → Var Γ .base → Term Op Γ .base
  | .skip, _, i => .var i
  | .chooseStyle b, _, i => .prim (.setBit b) (.var i)
  | .stamp, _, i => .prim .stamp (.var i)
  | .seq p q, _, i => .letE (lower p i) (lower q .here)
  | .locally p, _, i => .prim .restore (.pair (.var i) (lower p i))

theorem correct (write : Bool → A → A) (draw : A → A) (close : A → A → A)
    (p : Edit) {Γ : Ctx} (i : Var Γ .base) (ρ : Val A (context Γ)) :
    eval (meaning write draw close) (lower p i) ρ =
      act write draw close p (lookup i ρ) := by
  induction p generalizing Γ with
  | skip | chooseStyle _ | stamp => rfl
  | seq p q ih jh => simp only [lower,eval,ih,jh,act,lookup,Function.comp_apply]
  | locally p ih => simp only [lower,eval,meaning,act,ih]

def execute (write : Bool → A → A) (draw : A → A) (close : A → A → A)
    (p : Edit) (d : A) {s} (z : StackMachine.Stack A s) :=
  StackMachine.run (meaning write draw close)
    ((compile (StackMachine.target Op (meaning write draw close))
      (lower (Γ := [.base]) p .here)).code s) (((),d),z)

theorem complete (write : Bool → A → A) (draw : A → A) (close : A → A → A)
    (p : Edit) (d : A) {s} (z : StackMachine.Stack A s) :
    execute write draw close p d z = (act write draw close p d,z) := by
  rw [execute,StackMachine.compile_correct,correct]
  rfl

end Style
