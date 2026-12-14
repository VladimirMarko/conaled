import Applications.Stack.Uniform

namespace StackMachine
open FirstOrderCompiler
variable {P : Ty → Ty → Type} {Γ : Ctx} {B : Type} {a : Ty}

/-- Save the environment below the compiled expression, then make it
the first field of the result. The same block prepares a guard or binder. -/
def retain (x : Term P Γ a) (s : List Ty) :
    Program P (context Γ) s (.prod (context Γ) a) s :=
  .cons .dup (.cons .push ((compileCode x (context Γ :: s)).append (.cons .pop (.cons .swap .nil))))

theorem run_retain (op : {a b : Ty} → P a b → Val B a → Val B b)
    (x : Term P Γ a) (ρ : Val B (context Γ)) {s} (z : Stack B s) :
    run op (retain x s) (ρ,z) = ((ρ,eval op x ρ),z) := by
  change run op ((compileCode x (context Γ :: s)).append (.cons .pop (.cons .swap .nil)))
    (ρ,(ρ,z)) = _
  rw [run_append, compileCode_correct]
  rfl

theorem retain_instructions {P : Ty → Ty → Type} {Γ : Ctx} {a : Ty}
    (x : Term P Γ a) (s : List Ty) :
    (retain x s).instructions = (compileCode x s).instructions + 4 := by
  simp only [retain, Program.instructions, Program.instructions_append,
    uniform_code x (context Γ :: s) s]
  omega

end StackMachine
