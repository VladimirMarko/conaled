import Applications.Stack.Realization

/-! A source let and primitive addition compute `2 * x + 1`. The mathematical
primitive interpreter uses choice; code construction and supplied execution do
not. All correctness statements retain arbitrary typed stack tails. -/
namespace StackMachine.RealizationExamples
open FirstOrderCompiler
open SquareKit.ExecutableRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

inductive Prim : Ty → Ty → Type where
  | inc : Prim .base .base
  | add : Prim (.prod .base .base) .base

def execute : {a b : Ty} → Prim a b → Val Nat a → Val Nat b
  | _, _, .inc, x => x + 1
  | _, _, .add, x => x.1 + x.2

noncomputable def mathematical : {a b : Ty} → Prim a b → Val Nat a → Val Nat b :=
  fun p x => Classical.choose (show ∃ y, y = execute p x from ⟨execute p x, rfl⟩)

theorem execute_correct {a b : Ty} (p : Prim a b) (x : Val Nat a) :
    execute p x = mathematical p x :=
  (Classical.choose_spec (show ∃ y, y = execute p x from ⟨execute p x, rfl⟩)).symm

/-- Bind x+1, then add the bound value to the original x. -/
def source : Term Prim [.base] .base :=
  .letE (.prim .inc (.var .here))
    (.prim .add (.pair (.var .here) (.var (.there .here))))

def program := compileRealization mathematical source

def indexed := IndexedCode.ofTerm mathematical source

-- No second source term or per-program extraction theorem.
def runSelected (n : Nat) : Nat := (run execute (program.value []) (((), n), ())).1
def runIndexed (n : Nat) : Nat := (run execute (indexed.value []) (((), n), ())).1

theorem selected_correct (s : List Ty) (n : Nat) (z : Stack Nat s) :
    run execute (program.value s) (((), n), z) = (n + 1 + n, z) := by
  change run execute (compileCode source s) (((), n), z) = _
  rw [compileCode_correct]
  rfl

theorem selected_mathematical (s : List Ty) (n : Nat) (z : Stack Nat s) :
    run execute (program.value s) (((), n), z) = (eval mathematical source ((), n), z) :=
  compileCode_correct_of mathematical execute execute_correct source s ((), n) z

example : indexed.toRealization = program := by
  apply Realization.ext <;> rfl

example : program.recover = compile (target Prim mathematical) source :=
  recover_compileRealization mathematical source

-- Ordinary and staged indexed programs retain the entire same model contract.
def primitive : CodeRealization mathematical .base .base where
  model := Erased.mk (Certified.primitive .inc)
  value _ := .cons (.primitive .inc) .nil
  correct := by simp [Certified.primitive]

def indexedPrimitive : IndexedCode (Certified.primitive (meaning := mathematical) Prim.inc) :=
  ⟨fun _ => .cons (.primitive .inc) .nil, rfl⟩

def composed := CodeRealization.comp primitive primitive
def indexedComposed := IndexedCode.stagedComp indexedPrimitive indexedPrimitive

def runComposed (n : Nat) := (run execute (composed.value []) (n, ())).1
def runIndexedComposed (n : Nat) := (run execute (indexedComposed.value []) (n, ())).1

example : indexedComposed.toRealization = composed := by
  apply CodeRealization.eq_of_value_eq
  rfl

example (s : List Ty) (x : Nat) (z : Stack Nat s) :
    run mathematical (composed.value s) (x, z) =
      (mathematical Prim.inc (mathematical Prim.inc x), z) :=
  by simpa [composed, CodeRealization.comp, primitive, Realization.recover,
    Certified.comp, Certified.primitive] using CodeRealization.correct_run composed s x z

-- The caller can inspect an artifact without supplying any primitive interpreter.
def names : {a b : Ty} → Prim a b → String
  | _, _, .inc => "INC"
  | _, _, .add => "ADD"
def instructions := listing names (program.value [])

#guard runSelected 40 == 81
#guard runIndexed 40 == 81
#guard runComposed 40 == 42
#guard runIndexedComposed 40 == 42
#guard (run execute (program.value [.base]) (((), 40), (99, ()))).2.1 == 99
end StackMachine.RealizationExamples

/-! Independent held-out caller, retained after its frozen-interface trial. -/
namespace StackMachine.HeldOut
open FirstOrderCompiler StackMachine SquareKit.ExecutableRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
inductive Prim : Ty → Ty → Type where
 | shift : Prim .base .base
 | triple : Prim .base .base

def execute : {a b : Ty} → Prim a b → Val Nat a → Val Nat b
 | _, _, .shift, n => n + 4
 | _, _, .triple, n => 3 * n
noncomputable def meaning : {a b : Ty} → Prim a b → Val Nat a → Val Nat b :=
 fun p x => Classical.choose (show ∃ y, y = execute p x from ⟨execute p x, rfl⟩)
theorem primitive_correct {a b : Ty} (p : Prim a b) (x : Val Nat a) :
 execute p x = meaning p x :=
 (Classical.choose_spec (show ∃ y, y = execute p x from ⟨execute p x, rfl⟩)).symm
-- Bind (n+4,n), then triple its first projection; pair with second projection.
def source : Term Prim [.base] (.prod .base .base) :=
 .letE (.pair (.prim .shift (.var .here)) (.var .here))
   (.pair (.prim .triple (.fst (.var .here))) (.snd (.var .here)))
def code := compileCode source
def erased := compileRealization meaning source
def indexed := IndexedCode.ofTerm meaning source

theorem arbitrary_tail (s : List Ty) (n : Nat) (z : Stack Nat s) :
 run execute (erased.value s) (((),n),z) = (eval meaning source ((),n),z) :=
 compileCode_correct_of meaning execute primitive_correct source s ((),n) z

theorem arithmetic (s : List Ty) (n : Nat) (z : Stack Nat s) :
 run execute (code s) (((),n),z) = ((3 * (n+4),n),z) := by
 rw [code, compileCode_correct]; rfl

theorem recovery : erased.recover = compile (target Prim meaning) source :=
 recover_compileRealization meaning source

theorem models_agree : indexed.toRealization = erased := by
 apply Realization.ext <;> rfl

theorem indexed_arbitrary_tail (s : List Ty) (n : Nat) (z : Stack Nat s) :
 run execute (indexed.value s) (((),n),z) = (eval meaning source ((),n),z) :=
 arbitrary_tail s n z

def tail : Stack Nat [.prod .base .base, .base] := ((17,23),(91,()))
def runErased := run execute (erased.value [.prod .base .base, .base]) (((),6),tail)
def runIndexed := run execute (indexed.value [.prod .base .base, .base]) (((),6),tail)
#guard runErased == ((30,6),((17,23),(91,())))
#guard runIndexed == ((30,6),((17,23),(91,())))

open Squares
noncomputable def decode (n : Nat) : Nat :=
 Classical.choose (show ∃ y, y = n+5 from ⟨n+5,rfl⟩)
theorem decode_eq (n : Nat) : decode n = n+5 :=
 Classical.choose_spec (show ∃ y, y = n+5 from ⟨n+5,rfl⟩)
noncomputable abbrev shifted : Rep := ⟨Nat,Nat,decode⟩
noncomputable def stepModel : Square shifted shifted :=
 ⟨fun n => n+2, fun n => n+2, by intro n; simp [shifted,decode_eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]⟩
def step : Top shifted shifted := ⟨Erased.mk stepModel, fun n => n+2, by simp [stepModel]⟩
def stepIndexed : Indexed stepModel := ⟨fun n => n+2,rfl⟩
def composed := stagedHorizontal step step
def composedIndexed := Indexed.stagedHorizontal stepIndexed stepIndexed

theorem full_square : composed.recover = Squares.compose stepModel stepModel := by
 simpa [composed, stagedHorizontal_eq, step, Realization.recover] using recover_horizontal step step

theorem selected_agrees : composedIndexed.value = composed.value := rfl

theorem full_models_agree : composedIndexed.toTop = composed := by
 apply Realization.ext
 · simp [composedIndexed, Indexed.toTop, Indexed.stagedHorizontal, composed, stagedHorizontal, step]
 · rfl

theorem decoder_observation (n : Nat) : decode (composed.value n) = (n+5)+4 := by
 simp [composed,stagedHorizontal,step,decode_eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
#guard composed.value 6 == 10
#guard composedIndexed.value 6 == 10
theorem indexed_recovery : indexed.toRealization.recover = compile (target Prim meaning) source := by
 rw [models_agree]; exact recovery

theorem decoder_nonidentity : decode 0 ≠ (0 : Nat) := by rw [decode_eq]; decide

end StackMachine.HeldOut
