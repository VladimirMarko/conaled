import Applications.Stack.MeasuredRealization
import Examples.StackRealization

/-! Reuse the held-out source from the selection trial: bind `(n+4,n)`, then
return `(3*(n+4),n)` through both projections. Append projection and shift to
obtain `3*(n+4)+4`. The source has two primitive instructions and 27 structural
instructions; the continuation adds one projection and one primitive. -/
namespace StackMachine.MeasuredRealizationExamples
open FirstOrderCompiler
open HeldOut (Prim execute meaning primitive_correct source)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def code := compileCode source
def model := compileRealization meaning source

theorem source_count (s : List Ty) : (code s).instructions = 29 := by
  simp [code, compileCode, source, compile, compileVar, target, Certified.comp,
    Certified.pair, Certified.first, Certified.second, Certified.dup, Certified.swap,
    Certified.fst, Certified.snd, Certified.primitive, Certified.ident,
    Program.instructions_append, Program.instructions]

theorem direct_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (code s) (((), n), z) =
      ((eval meaning source ((), n), z), 29) := by
  rw [code, compileCode_measured_correct_of meaning execute primitive_correct]
  rw [← code, source_count]

theorem direct_arithmetic (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (code s) (((), n), z) = (( (3 * (n+4), n), z), 29) := by
  rw [code, compileCode_measured_correct_of execute execute (fun _ _ => rfl)]
  rw [← code, source_count]
  rfl

theorem adapter_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (model.value s) (((), n), z) =
      ((model.recover.spec ((), n), z), 29) := by
  rw [model.measured_correct_of execute primitive_correct]
  exact congrArg (fun k => ((model.recover.spec ((), n), z), k)) (source_count s)

theorem selected_models_count (s : List Ty) :
    (code s).instructions = ((compile (target Prim meaning) source).code s).instructions :=
  compileCode_instructions meaning source s

theorem model_budget : model.recover.Budget 29 := by
  rw [model, recover_compileRealization]
  apply Certified.Budget.of_instructions
  intro s
  rw [← compileCode_instructions meaning source s]
  rw [← code, source_count]

theorem adapter_budget (s : List Ty) (n : Nat) (z : Stack Nat s) :
    (runMeasured execute (model.value s) (((), n), z)).2 ≤ 29 :=
  model.cost_le model_budget execute s ((), n) z

def finish := Certified.comp (Certified.primitive (meaning := execute) Prim.shift)
  (Certified.fst .base .base)

def composed (s : List Ty) := (code s).append (finish.code s)

theorem composed_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (composed s) (((), n), z) = ((3 * (n+4)+4, z), 31) := by
  rw [composed, runMeasured_append, direct_arithmetic]
  rfl

/-- The optional complete model uses the original compiler and budget laws. -/
noncomputable def complete :=
  Certified.comp
    (Certified.comp (Certified.primitive (meaning := meaning) Prim.shift)
      (Certified.fst .base .base))
    (compile (target Prim meaning) source)

theorem complete_code : complete.code = composed := by
  funext s
  change ((compile (target Prim meaning) source).code s).append _ = _
  rw [compile_code_independent meaning unitMeaning source]
  rfl

theorem complete_budget : complete.Budget (29+2) := by
  apply Certified.Budget.comp (m := 29) (n := 2)
  · have hb := model_budget
    rw [model, recover_compileRealization] at hb
    exact hb
  · change (Certified.comp (Certified.primitive (meaning := meaning) Prim.shift)
      (Certified.fst .base .base)).Budget (1+1)
    apply Certified.Budget.comp (m := 1) (n := 1)
    · apply Certified.Budget.of_instructions
      intro s
      exact Nat.le_refl 1
    · exact Certified.Budget.primitive Prim.shift

theorem composed_budget (s : List Ty) (n : Nat) (z : Stack Nat s) :
    (runMeasured execute (composed s) (((), n), z)).2 ≤ 31 := by
  have hb := complete_budget s ((), n) z
  rw [runMeasured_cost, complete_code] at hb
  simpa only [runMeasured_cost] using hb

/-- Equal values do not determine the instrumented execution cost. -/
theorem padded_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute ((code s).append padding) (((), n), z) =
      (((3 * (n+4), n), z), 33) := by
  rw [append_padding, direct_arithmetic]

theorem padding_separates (s : List Ty) (n : Nat) (z : Stack Nat s) :
    (runMeasured execute ((code s).append padding) (((), n), z)).1 =
      (runMeasured execute (code s) (((), n), z)).1 ∧
    (runMeasured execute ((code s).append padding) (((), n), z)).2 ≠
      (runMeasured execute (code s) (((), n), z)).2 :=
  padding_changes_cost execute (code s) (((), n), z)

def empty (n : Nat) := runMeasured execute (code []) (((), n), ())
def nested (n : Nat) :=
  runMeasured execute (code [.prod .base .base, .base]) (((), n), HeldOut.tail)
def adapted (n : Nat) :=
  runMeasured execute (model.value [.prod .base .base, .base]) (((), n), HeldOut.tail)
def composedNested (n : Nat) :=
  runMeasured execute (composed [.prod .base .base, .base]) (((), n), HeldOut.tail)
def padded (n : Nat) := runMeasured execute ((code []).append padding) (((), n), ())

example : empty 6 = (((30, 6), ()), 29) := direct_arithmetic [] 6 ()
example : nested 6 = (((30, 6), ((17, 23), (91, ()))), 29) :=
  direct_arithmetic _ 6 HeldOut.tail
example : composedNested 6 = ((34, ((17, 23), (91, ()))), 31) :=
  composed_contract _ 6 HeldOut.tail
example : padded 6 = (((30, 6), ()), 33) := padded_contract [] 6 ()

end StackMachine.MeasuredRealizationExamples
