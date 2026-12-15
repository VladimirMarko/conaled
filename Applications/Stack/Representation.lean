import SquareKit.FirstOrderRepresentation
import Applications.Stack.Interpretation

namespace FirstOrderCompiler.Representation
variable {P Q : Ty → Ty → Type}
/-- Compile a source term through the recovered images. The output is
evaluated in the requested source algebra and the saved stack survives. -/
theorem run_image (d : Provider P Q) (law : Coherent d) {A : Type} (g : Algebra Q A)
    {Γ : Ctx} {a : Ty} (t : Term P Γ a) (s : List Ty) (ρ : Val A (context Γ))
    (z : StackMachine.Stack A s) :
    StackMachine.run g ((StackMachine.interpreted (image d) g t).code s) (ρ,z) =
      (eval (d A g) t ρ,z) := by
  rw [StackMachine.interpreted_correct, pull_image d law]
end FirstOrderCompiler.Representation
