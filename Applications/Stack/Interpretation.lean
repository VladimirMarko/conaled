import SquareKit.FirstOrderInterpretation
import Applications.Stack.PrimitiveCalls

/-! Interpret through target stack programs, preserving arbitrary tails. -/
namespace StackMachine
open FirstOrderCompiler
variable {P Q : Ty → Ty → Type} {B : Type}
  (i : Interpretation P Q) (op : {a b : Ty} → Q a b → Val B a → Val B b)

def interpreted (t : Term P Γ a) : Certified Q op (context Γ) a :=
  compile (Interpretation.target i (target Q op)) t

theorem interpreted_correct (t : Term P Γ a) (s : List Ty)
    (ρ : Val B (context Γ)) (z : Stack B s) :
    run op ((interpreted i op t).code s) (ρ, z) =
      (eval (Interpretation.pull i op) t ρ, z) := by
  rw [Certified.correct]
  exact congrArg (fun x => (x, z))
    (compile_sound _ (Interpretation.sound i (sound Q op)) t ρ)

theorem interpreted_agrees (t : Term P Γ a) (s : List Ty)
    (ρ : Val B (context Γ)) (z : Stack B s) :
    run op ((interpreted i op t).code s) (ρ, z) =
      run op ((compile (target Q op) (Interpretation.translate i t)).code s) (ρ,z) := by
  rw [interpreted_correct, compile_correct, Interpretation.eval_translate]

end StackMachine
