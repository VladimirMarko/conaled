import Applications.Stack.Machine

/-! Compile a literal suffix at any ground expression in a first-order term. -/
namespace StackMachine.WordCode
open FirstOrderCompiler

inductive Mark (α : Type) : Ty → Ty → Type
  | add (x : α) : Mark α .base .base

variable {α : Type} {Γ : Ctx} {a : Ty}

def meaning : {a b : Ty} → Mark α a b → Val (List α) a → Val (List α) b
  | _, _, .add x, w => w ++ [x]

def emit : List α → Term (Mark α) Γ .base → Term (Mark α) Γ .base
  | [], t => t
  | x :: xs, t => emit xs (.prim (.add x) t)

theorem emit_eq (xs : List α) (t : Term (Mark α) Γ .base) (ρ : Val (List α) (context Γ)) :
    eval meaning (emit xs t) ρ = List.append (eval meaning t ρ) xs := by
  induction xs generalizing t with
  | nil => simp [emit]
  | cons b bs ih => simp [emit,ih,eval,meaning]

def execute (t : Term (Mark α) Γ a) (ρ : Val (List α) (context Γ)) {s} (z : Stack (List α) s) :=
  run meaning ((compile (target (Mark α) meaning) t).code s) (ρ,z)

theorem execute_eq (t : Term (Mark α) Γ a) (ρ : Val (List α) (context Γ)) {s}
    (z : Stack (List α) s) : execute t ρ z = (eval meaning t ρ,z) :=
  compile_correct meaning t s ρ z

end StackMachine.WordCode
