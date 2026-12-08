import Trial
import Applications.Stack.MeasuredRealization

/-! A post-authoring maintenance check, separate from frozen timing inputs. -/
namespace RealizationCosts.MaintenanceBudget
open FirstOrderCompiler StackMachine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

-- Ordinary code/certificate clients can keep this one general bridge.
theorem old_transfer
    {B : Type} {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}
    (f : Certified Prim meaning a b)
    (code : ∀ s, Program Prim a s b s) (hc : code = f.code)
    (hf : f.Budget n)
    (execute : {a b : Ty} → Prim a b → Val B a → Val B b)
    (s : List Ty) (x : Val B a) (z : StackMachine.Stack B s) :
    (runMeasured execute (code s) (x,z)).2 ≤ n := by
  rw [runMeasured_cost, hc]
  simpa only [runMeasured_cost] using hf s x z

-- The library already supplies the corresponding packaged bridge.
theorem selected_transfer
    {B : Type} {Prim : Ty → Ty → Type}
    {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}
    (f : CodeRealization meaning a b) (hf : f.recover.Budget n)
    (execute : {a b : Ty} → Prim a b → Val B a → Val B b)
    (s : List Ty) (x : Val B a) (z : StackMachine.Stack B s) :
    (runMeasured execute (f.value s) (x,z)).2 ≤ n :=
  f.cost_le hf execute s x z

-- Reapply both routes after the existing primitive-model change, for every
-- source and stack tail. The same supplied budget is required in both.
theorem old_changed
    (k : Nat) (t : Term StackMachine.RealizationExamples.Prim Γ a)
    (hf : (compile (target _ (RealizationCosts.Stack.changedMeaning k)) t).Budget n)
    (s : List Ty) (x : Val Nat (context Γ)) (z : StackMachine.Stack Nat s) :
    (runMeasured (RealizationCosts.Stack.executeShift k) (compileCode t s) (x,z)).2 ≤ n :=
  old_transfer _ (compileCode t)
    (compile_code_independent unitMeaning (RealizationCosts.Stack.changedMeaning k) t)
    hf (RealizationCosts.Stack.executeShift k) s x z

theorem selected_changed
    (k : Nat) (t : Term StackMachine.RealizationExamples.Prim Γ a)
    (hf : (compile (target _ (RealizationCosts.Stack.changedMeaning k)) t).Budget n)
    (s : List Ty) (x : Val Nat (context Γ)) (z : StackMachine.Stack Nat s) :
    (runMeasured (RealizationCosts.Stack.executeShift k)
      ((compileRealization (RealizationCosts.Stack.changedMeaning k) t).value s) (x,z)).2 ≤ n := by
  apply CodeRealization.cost_le
  simpa only [recover_compileRealization] using hf

-- Value correctness still needs primitive agreement; a cost bound alone does
-- not identify the result. Retain the complete changed model, not its old meaning.
theorem changed_value
    (k : Nat) (t : Term StackMachine.RealizationExamples.Prim Γ a)
    (s : List Ty) (x : Val Nat (context Γ)) (z : StackMachine.Stack Nat s) :
    runMeasured (RealizationCosts.Stack.executeShift k)
      ((compileRealization (RealizationCosts.Stack.changedMeaning k) t).value s) (x,z) =
      (((compileRealization (RealizationCosts.Stack.changedMeaning k) t).recover.spec x,z),
       ((compileRealization (RealizationCosts.Stack.changedMeaning k) t).value s).instructions) :=
  CodeRealization.measured_correct_of _ _ (RealizationCosts.Stack.changed_meaning_correct k) s x z

theorem two_increments_budget (k : Nat) :
    (compile (target _ (RealizationCosts.Stack.changedMeaning k))
      (RealizationCosts.Stack.source 2)).Budget 3 := by
  apply Certified.Budget.of_instructions
  intro s
  exact Nat.le_refl 3

theorem changed_source_budget (k : Nat) :
    (compile (target _ (RealizationCosts.Stack.changedMeaning k))
      StackMachine.RealizationExamples.source).Budget 100 := by
  apply Certified.Budget.of_instructions
  intro s
  rw [← compileCode_instructions (RealizationCosts.Stack.changedMeaning k)]
  simp [compileCode, StackMachine.RealizationExamples.source, compile, compileVar,
    target, Certified.comp, Certified.pair, Certified.ident, Certified.primitive,
    Certified.fst, Certified.snd, Certified.dup, Certified.first, Certified.second, Certified.swap,
    Program.instructions_append, Program.instructions]

example :
    runMeasured (RealizationCosts.Stack.executeShift 3)
      ((compileRealization (RealizationCosts.Stack.changedMeaning 3)
        (RealizationCosts.Stack.source 2)).value [.base]) (((),7),(99,())) =
      ((13,(99,())),3) := by rfl

-- Source maintenance: the same generic code-independence/budget bridge covers
-- the existing let-bound changed client. No fresh extraction/count theorem.
example (hf : (compile (target _ (RealizationCosts.Stack.changedMeaning 3))
    StackMachine.RealizationExamples.source).Budget n)
    (s : List Ty) (x : Nat) (z : StackMachine.Stack Nat s) :
    (runMeasured (RealizationCosts.Stack.executeShift 3)
      ((compileRealization (RealizationCosts.Stack.changedMeaning 3)
        StackMachine.RealizationExamples.source).value s) (((),x),z)).2 ≤ n :=
  selected_changed 3 StackMachine.RealizationExamples.source hf s ((),x) z

example (x : Nat) (s : List Ty) (z : StackMachine.Stack Nat s) :
    (runMeasured (RealizationCosts.Stack.executeShift 3)
      ((compileRealization (RealizationCosts.Stack.changedMeaning 3)
        StackMachine.RealizationExamples.source).value s) (((),x),z)).2 ≤ 100 :=
  selected_changed 3 StackMachine.RealizationExamples.source
    (changed_source_budget 3) s ((),x) z

#eval (compileCode StackMachine.RealizationExamples.source []).instructions
#eval runMeasured (RealizationCosts.Stack.executeShift 3)
  ((compileRealization (RealizationCosts.Stack.changedMeaning 3)
    StackMachine.RealizationExamples.source).value [.base]) (((),7),(99,()))

end RealizationCosts.MaintenanceBudget
