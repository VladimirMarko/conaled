import Applications.Stack.MeasuredRealization
import Examples.StackRealization

namespace RealizationAuthorTrial.MB
open FirstOrderCompiler StackMachine
open StackMachine.HeldOut (Prim execute meaning primitive_correct)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Bind the pair once, then use both projections of that bound variable. -/
def source : Term Prim [.base] (.prod .base .base) :=
  .letE (.pair (.prim .shift (.var .here)) (.prim .triple (.var .here)))
    (.pair (.prim .triple (.snd (.var .here)))
      (.prim .shift (.fst (.var .here))))

def code := compileCode source

/-- Retain the entire original compiler result, including its specification. -/
noncomputable def model := compile (target Prim meaning) source

theorem selected_code : code = model.code :=
  compile_code_independent unitMeaning meaning source

theorem meanings_same_code :
    (compile (target Prim execute) source).code =
      (compile (target Prim meaning) source).code :=
  compile_code_independent execute meaning source

/-- Pairing adds seven structural instructions. The bound pair costs eleven,
the body thirteen, and the let's environment extension seven: 11 + 13 + 7. -/
theorem source_count (s : List Ty) : (code s).instructions = 31 := by
  simp [code, compileCode, source, compile, compileVar, target, Certified.comp,
    Certified.pair, Certified.first, Certified.second, Certified.dup, Certified.swap,
    Certified.fst, Certified.snd, Certified.primitive, Certified.ident,
    Program.instructions_append, Program.instructions]

theorem meanings_same_count (s : List Ty) :
    ((compile (target Prim execute) source).code s).instructions =
      ((compile (target Prim meaning) source).code s).instructions := by
  rw [meanings_same_code]

theorem mathematical_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (code s) (((), n), z) =
      ((eval meaning source ((), n), z), 31) := by
  rw [code, compileCode_measured_correct_of meaning execute primitive_correct]
  rw [← code, source_count]

theorem arithmetic_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (code s) (((), n), z) = (((9 * n, n + 8), z), 31) := by
  rw [code, compileCode_measured_correct_of execute execute (fun _ _ => rfl)]
  rw [← code, source_count]
  simp [source, eval, lookup, execute, ← Nat.mul_assoc, Nat.add_assoc]

theorem model_spec (ρ : Val Nat (context [.base])) :
    model.spec ρ = eval meaning source ρ :=
  SquareKit.FirstOrderNaturality.compile_sound _ (StackMachine.sound Prim meaning) source ρ

theorem complete_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (code s) (((), n), z) =
      ((model.spec ((), n), z), 31) := by
  rw [model_spec]
  exact mathematical_contract s n z

theorem model_budget : model.Budget 31 := by
  apply Certified.Budget.of_instructions
  intro s
  rw [← selected_code, source_count]

/-- Any budget of the retained model transfers to the selected executable code. -/
theorem transfer_budget {k : Nat} (h : model.Budget k)
    (s : List Ty) (ρ : Val Nat (context [.base])) (z : Stack Nat s) :
    (runMeasured execute (code s) (ρ, z)).2 ≤ k := by
  have hb := h s ρ z
  rw [runMeasured_cost, ← selected_code] at hb
  simpa only [runMeasured_cost] using hb

theorem selected_budget (s : List Ty) (n : Nat) (z : Stack Nat s) :
    (runMeasured execute (code s) (((), n), z)).2 ≤ 31 :=
  transfer_budget model_budget s ((), n) z

theorem padded_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute ((code s).append padding) (((), n), z) =
      (((9 * n, n + 8), z), 35) := by
  rw [append_padding, arithmetic_contract]

theorem padding_separates (s : List Ty) (n : Nat) (z : Stack Nat s) :
    (runMeasured execute ((code s).append padding) (((), n), z)).1 =
      (runMeasured execute (code s) (((), n), z)).1 ∧
    (runMeasured execute ((code s).append padding) (((), n), z)).2 ≠
      (runMeasured execute (code s) (((), n), z)).2 :=
  padding_changes_cost execute (code s) (((), n), z)

def tail : Stack Nat [.prod .base .base, .base] := ((11, 13), (19, ()))

def empty (n : Nat) := runMeasured execute (code []) (((), n), ())
def nested (n : Nat) :=
  runMeasured execute (code [.prod .base .base, .base]) (((), n), tail)

example : empty 0 = (((0, 8), ()), 31) := arithmetic_contract [] 0 ()
example : empty 5 = (((45, 13), ()), 31) := arithmetic_contract [] 5 ()
example : nested 0 = (((0, 8), ((11, 13), (19, ()))), 31) :=
  arithmetic_contract _ 0 tail
example : nested 5 = (((45, 13), ((11, 13), (19, ()))), 31) :=
  arithmetic_contract _ 5 tail

def finish := Certified.comp (Certified.primitive (meaning := execute) Prim.triple)
  (Certified.snd .base .base)

noncomputable def finishModel :=
  Certified.comp (Certified.primitive (meaning := meaning) Prim.triple)
    (Certified.snd .base .base)

def composed (s : List Ty) := (code s).append (finish.code s)

noncomputable def complete := Certified.comp finishModel model

theorem finish_code : finishModel.code = finish.code := rfl

theorem finish_count (s : List Ty) : (finish.code s).instructions = 2 := rfl

theorem composed_count (s : List Ty) : (composed s).instructions = 31 + 2 := by
  rw [composed, Program.instructions_append, source_count, finish_count]

/-- Reuse the first measured contract, including the unchanged arbitrary tail. -/
theorem composed_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (composed s) (((), n), z) = ((3 * (n + 8), z), 33) := by
  rw [composed, runMeasured_append, arithmetic_contract]
  rfl

theorem complete_code : complete.code = composed := by
  funext s
  change (model.code s).append (finishModel.code s) = _
  rw [← selected_code, finish_code]
  rfl

theorem finish_budget : finishModel.Budget 2 := by
  change (Certified.comp (Certified.primitive (meaning := meaning) Prim.triple)
    (Certified.snd .base .base)).Budget (1 + 1)
  apply Certified.Budget.comp (m := 1) (n := 1)
  · apply Certified.Budget.of_instructions
    intro s
    exact Nat.le_refl 1
  · exact Certified.Budget.primitive Prim.triple

theorem complete_budget : complete.Budget (31 + 2) :=
  Certified.Budget.comp model_budget finish_budget

theorem transfer_composed_budget {k : Nat} (h : complete.Budget k)
    (s : List Ty) (ρ : Val Nat (context [.base])) (z : Stack Nat s) :
    (runMeasured execute (composed s) (ρ, z)).2 ≤ k := by
  have hb := h s ρ z
  rw [runMeasured_cost, complete_code] at hb
  simpa only [runMeasured_cost] using hb

theorem composed_budget (s : List Ty) (n : Nat) (z : Stack Nat s) :
    (runMeasured execute (composed s) (((), n), z)).2 ≤ 33 :=
  transfer_composed_budget complete_budget s ((), n) z

def composedEmpty (n : Nat) := runMeasured execute (composed []) (((), n), ())
def composedNested (n : Nat) :=
  runMeasured execute (composed [.prod .base .base, .base]) (((), n), tail)

example : composedEmpty 0 = ((24, ()), 33) := composed_contract [] 0 ()
example : composedEmpty 5 = ((39, ()), 33) := composed_contract [] 5 ()
example : composedNested 0 = ((24, ((11, 13), (19, ()))), 33) :=
  composed_contract _ 0 tail
example : composedNested 5 = ((39, ((11, 13), (19, ()))), 33) :=
  composed_contract _ 5 tail

end RealizationAuthorTrial.MB
