import Applications.Stack.Realization
import Applications.Stack.Measured

/-! Selected code uses the existing measured interpreter. The value contract
retains every stack tail; the cost is the existing unit instruction tariff. -/
namespace StackMachine
open FirstOrderCompiler
variable {B : Type} {Prim : Ty → Ty → Type}

theorem Program.instructions_append (p : Program Prim a s b t)
    (q : Program Prim b t c u) : (p.append q).instructions = p.instructions + q.instructions := by
  induction p with
  | nil => simp [Program.append, Program.instructions]
  | cons i p ih => simp only [Program.append, Program.instructions, ih, Nat.add_assoc]

/-- Combine semantic realization and instruction accounting for one source. -/
theorem compileCode_measured_correct_of
    (meaning execute : {a b : Ty} → Prim a b → Val B a → Val B b)
    (h : ∀ {a b} (p : Prim a b) x, execute p x = meaning p x)
    (t : Term Prim Γ a) (s : List Ty) (ρ : Val B (context Γ)) (z : Stack B s) :
    runMeasured execute (compileCode t s) (ρ, z) =
      ((eval meaning t ρ, z), (compileCode t s).instructions) := by
  apply Prod.ext
  · rw [runMeasured_value, compileCode_correct_of meaning execute h]
  · exact runMeasured_cost execute _ _

/-- Selection preserves the instruction count of every original compiler model,
including models over a different base carrier. -/
theorem compileCode_instructions {C : Type}
    (meaning : {a b : Ty} → Prim a b → Val C a → Val C b)
    (t : Term Prim Γ a) (s : List Ty) :
    (compileCode t s).instructions =
      ((compile (target Prim meaning) t).code s).instructions := by
  rw [compileCode, compile_code_independent unitMeaning meaning t]

namespace Certified
variable {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}

/-- A static instruction bound suffices for the existing execution budget. -/
theorem Budget.of_instructions (f : Certified Prim meaning a b)
    (h : ∀ s, (f.code s).instructions ≤ n) : f.Budget n := by
  intro s x z
  rw [runMeasured_cost]
  exact h s
end Certified

namespace CodeRealization
variable {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}

/-- Optional complete-model clients reuse their recovered value contract. The
recovered specification occurs only in the proposition, never in execution. -/
theorem measured_correct_of (f : CodeRealization meaning a b)
    (execute : {a b : Ty} → Prim a b → Val B a → Val B b)
    (h : ∀ {a b} (p : Prim a b) x, execute p x = meaning p x)
    (s : List Ty) (x : Val B a) (z : Stack B s) :
    runMeasured execute (f.value s) (x, z) =
      ((f.recover.spec x, z), (f.value s).instructions) := by
  apply Prod.ext
  · rw [runMeasured_value]
    have he : @execute = @meaning := by funext a b p x; exact h p x
    rw [he, f.correct_run]
  · exact runMeasured_cost execute _ _

/-- Existing model budgets apply to selected execution under any interpreter:
the unit instruction tariff does not inspect primitive implementations. -/
theorem cost_le (f : CodeRealization meaning a b) (hf : f.recover.Budget n)
    (execute : {a b : Ty} → Prim a b → Val B a → Val B b)
    (s : List Ty) (x : Val B a) (z : Stack B s) :
    (runMeasured execute (f.value s) (x, z)).2 ≤ n := by
  rw [runMeasured_cost, f.correct]
  simpa only [runMeasured_cost, SquareKit.ExecutableRealization.Realization.recover]
    using hf s x z
end CodeRealization
end StackMachine
