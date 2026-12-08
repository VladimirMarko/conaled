import Applications.Stack.MeasuredRealization
import Examples.StackRealization

namespace RealizationAuthorTrial.MC
open FirstOrderCompiler StackMachine
open StackMachine.HeldOut (Prim execute meaning primitive_correct)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Bind the pair once; both projections refer to that source binding. -/
def source : Term Prim [.base] (.prod .base .base) :=
  .letE (.pair (.prim .shift (.var .here)) (.prim .triple (.var .here)))
    (.pair (.prim .triple (.snd (.var .here)))
      (.prim .shift (.fst (.var .here))))

def program := compileRealization meaning source

noncomputable def complete := compile (target Prim meaning) source

theorem recovery : program.recover = complete :=
  recover_compileRealization meaning source

theorem selected_code : program.value = complete.code := by
  rw [← recovery]
  exact program.correct

theorem meanings_agree : @meaning = @execute := by
  funext a b p x
  exact (primitive_correct p x).symm

theorem recovered_spec (n : Nat) :
    program.recover.spec ((), n) = (9 * n, n + 8) := by
  rw [recovery]
  change (compile (target Prim meaning) source).spec ((), n) = _
  calc
    _ = eval meaning source ((), n) :=
      FirstOrderCompiler.compile_sound (target Prim meaning) (sound Prim meaning)
        source ((), n)
    _ = (9 * n, n + 8) := by
      rw [meanings_agree]
      simp [source, eval, lookup, execute, ← Nat.mul_assoc, Nat.add_assoc]

/-- Pairing costs seven structural instructions. The binding costs 11,
extending the environment costs seven, and the body costs 13: total 31. -/
theorem source_count (s : List Ty) : (program.value s).instructions = 31 := by
  change (compileCode source s).instructions = 31
  simp [compileCode, source, compile, compileVar, target, Certified.comp,
    Certified.pair, Certified.first, Certified.second, Certified.dup, Certified.swap,
    Certified.fst, Certified.snd, Certified.primitive, Certified.ident,
    Program.instructions_append, Program.instructions]

theorem measured_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (program.value s) (((), n), z) =
      (((9 * n, n + 8), z), 31) := by
  rw [program.measured_correct_of execute primitive_correct, recovered_spec, source_count]

theorem model_budget : program.recover.Budget 31 := by
  rw [recovery]
  apply Certified.Budget.of_instructions
  intro s
  rw [← selected_code]
  exact (source_count s).le

theorem complete_budget : complete.Budget 31 := by
  rw [← recovery]
  exact model_budget

theorem selected_budget (s : List Ty) (n : Nat) (z : Stack Nat s) :
    (runMeasured execute (program.value s) (((), n), z)).2 ≤ 31 :=
  program.cost_le model_budget execute s ((), n) z

theorem code_independent :
    (compile (target Prim execute) source).code =
      (compile (target Prim meaning) source).code :=
  compile_code_independent execute meaning source

theorem count_independent (s : List Ty) :
    ((compile (target Prim execute) source).code s).instructions =
      ((compile (target Prim meaning) source).code s).instructions := by
  rw [code_independent]

theorem padded_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute ((program.value s).append padding) (((), n), z) =
      (((9 * n, n + 8), z), 35) := by
  rw [append_padding, measured_contract]

theorem padding_separates (s : List Ty) (n : Nat) (z : Stack Nat s) :
    (runMeasured execute ((program.value s).append padding) (((), n), z)).1 =
      (runMeasured execute (program.value s) (((), n), z)).1 ∧
    (runMeasured execute ((program.value s).append padding) (((), n), z)).2 ≠
      (runMeasured execute (program.value s) (((), n), z)).2 :=
  padding_changes_cost execute (program.value s) (((), n), z)

def tail : Stack Nat [.prod .base .base, .base] := ((11, 13), (19, ()))

def runEmpty (n : Nat) := runMeasured execute (program.value []) (((), n), ())
def runNested (n : Nat) :=
  runMeasured execute (program.value [.prod .base .base, .base]) (((), n), tail)

example : runEmpty 0 = (((0, 8), ()), 31) := measured_contract [] 0 ()
example : runEmpty 5 = (((45, 13), ()), 31) := measured_contract [] 5 ()
example : runNested 0 = (((0, 8), ((11, 13), (19, ()))), 31) :=
  measured_contract _ 0 tail
example : runNested 5 = (((45, 13), ((11, 13), (19, ()))), 31) :=
  measured_contract _ 5 tail

/-- The continuation selects the second result and triples it. -/
def finish : CodeRealization meaning (.prod .base .base) .base where
  model := Erased.mk
    (Certified.comp (Certified.primitive Prim.triple) (Certified.snd .base .base))
  value _ := .cons .snd (.cons (.primitive Prim.triple) .nil)
  correct := by
    simp only [Erased.out_mk]
    rfl

theorem finish_recovery :
    finish.recover =
      Certified.comp (Certified.primitive (meaning := meaning) Prim.triple)
        (Certified.snd .base .base) :=
  Erased.out_mk _

theorem finish_count (s : List Ty) : (finish.value s).instructions = 2 := rfl

theorem finish_contract (s : List Ty) (p : Nat × Nat) (z : Stack Nat s) :
    runMeasured execute (finish.value s) (p, z) = ((3 * p.2, z), 2) := rfl

theorem finish_budget : finish.recover.Budget 2 := by
  rw [finish_recovery]
  apply Certified.Budget.comp (m := 1) (n := 1)
  · apply Certified.Budget.of_instructions
    intro s
    exact Nat.le_refl 1
  · exact Certified.Budget.primitive Prim.triple

def composed := CodeRealization.comp finish program

noncomputable def completeComposed :=
  Certified.comp
    (Certified.comp (Certified.primitive (meaning := meaning) Prim.triple)
      (Certified.snd .base .base))
    complete

theorem composed_recovery : composed.recover = completeComposed := by
  rw [composed, CodeRealization.recover_comp, recovery, finish_recovery]
  rfl

theorem composed_selected_code : composed.value = completeComposed.code := by
  rw [← composed_recovery]
  exact composed.correct

theorem additional_count (s : List Ty) :
    (composed.value s).instructions = (program.value s).instructions + 2 := by
  change ((program.value s).append (finish.value s)).instructions = _
  rw [Program.instructions_append, finish_count]

theorem composed_count (s : List Ty) : (composed.value s).instructions = 33 := by
  rw [additional_count, source_count]

/-- Reuse the first-stage theorem, retaining its arbitrary tail. -/
theorem composed_contract (s : List Ty) (n : Nat) (z : Stack Nat s) :
    runMeasured execute (composed.value s) (((), n), z) =
      ((3 * (n + 8), z), 33) := by
  change runMeasured execute ((program.value s).append (finish.value s)) (((), n), z) = _
  rw [runMeasured_append, measured_contract]
  rfl

theorem composed_model_budget : composed.recover.Budget (31 + 2) := by
  rw [composed, CodeRealization.recover_comp]
  exact Certified.Budget.comp model_budget finish_budget

theorem complete_composed_budget : completeComposed.Budget (31 + 2) := by
  rw [← composed_recovery]
  exact composed_model_budget

theorem composed_budget (s : List Ty) (n : Nat) (z : Stack Nat s) :
    (runMeasured execute (composed.value s) (((), n), z)).2 ≤ 33 :=
  composed.cost_le composed_model_budget execute s ((), n) z

def runComposedEmpty (n : Nat) :=
  runMeasured execute (composed.value []) (((), n), ())
def runComposedNested (n : Nat) :=
  runMeasured execute (composed.value [.prod .base .base, .base]) (((), n), tail)

example : runComposedEmpty 0 = ((24, ()), 33) := composed_contract [] 0 ()
example : runComposedEmpty 5 = ((39, ()), 33) := composed_contract [] 5 ()
example : runComposedNested 0 = ((24, ((11, 13), (19, ()))), 33) :=
  composed_contract _ 0 tail
example : runComposedNested 5 = ((39, ((11, 13), (19, ()))), 33) :=
  composed_contract _ 5 tail

end RealizationAuthorTrial.MC
