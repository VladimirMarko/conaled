import Applications.Stack.MeasuredRealization

namespace RealizationAuthorTrial.SB
open FirstOrderCompiler StackMachine

variable {Prim : Ty → Ty → Type}

/-- Bind the primitive result, retaining the original input under the binder. -/
def source (p : Prim .base .base) : Term Prim [.base] (.prod .base .base) :=
  .letE (.prim p (.var .here))
    (.pair (.var .here) (.var (.there .here)))

/-- Code generation has no carrier or primitive interpretation argument. -/
def selected (p : Prim .base .base) (s : List Ty) :
    Program Prim (context [.base]) s (.prod .base .base) s :=
  compileCode (source p) s

theorem selected_eq_compile {B : Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (p : Prim .base .base) (s : List Ty) :
    selected p s = (compile (target Prim meaning) (source p)).code s :=
  congrFun (compile_code_independent unitMeaning meaning (source p)) s

theorem selected_listing (p : Prim .base .base) (s : List Ty)
    (name : {a b : Ty} → Prim a b → String) :
    listing name (selected p s) =
      ["DUP", "SWAP", "PUSH", "SND", name p, "POP", "SWAP", "PUSH", "POP",
       "DUP", "SWAP", "PUSH", "FST", "SND", "POP", "SWAP", "PUSH", "SND", "POP"] := rfl

theorem instructions_eq_listing_length
    (name : {a b : Ty} → Prim a b → String) (code : Program Prim a s b t) :
    code.instructions = (listing name code).length := by
  induction code with
  | nil => rfl
  | cons i code ih =>
    cases i <;> simp [Program.instructions, listing, ih, Nat.add_comm]

theorem selected_instructions (p : Prim .base .base) (s : List Ty) :
    (selected p s).instructions = 19 := by
  rw [instructions_eq_listing_length (fun _ => "primitive"), selected_listing]
  rfl

theorem selected_correct {B : Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (p : Prim .base .base) (s : List Ty) (x : B) (z : Stack B s) :
    run meaning (selected p s) (((), x), z) = ((meaning p x, x), z) := by
  exact compileCode_correct meaning (source p) s ((), x) z

inductive Primitive : Ty → Ty → Type where
  | operation : Primitive .base .base

opaque token : Primitive .base .base := .operation

def generated (s : List Ty) :
    Program Primitive (context [.base]) s (.prod .base .base) s :=
  selected token s

/-- Project the original input and rebuild the one-variable source environment. -/
def restart (s : List Ty) :
    Program Prim (.prod .base .base) s (context [.base]) s :=
  .cons .snd (.cons .dup (.cons .push (.cons .terminal (.cons .pop .nil))))

def repeated (p : Prim .base .base) (s : List Ty) :
    Program Prim (context [.base]) s (.prod .base .base) s :=
  (selected p s).append ((restart s).append (selected p s))

theorem repeated_eq_compile {B : Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (p : Prim .base .base) (s : List Ty) :
    repeated p s =
      ((compile (target Prim meaning) (source p)).code s).append
        ((restart s).append ((compile (target Prim meaning) (source p)).code s)) := by
  simp only [repeated, selected_eq_compile meaning]

theorem repeated_instructions_add (p : Prim .base .base) (s : List Ty) :
    (repeated p s).instructions =
      (selected p s).instructions + (restart (Prim := Prim) s).instructions +
        (selected p s).instructions := by
  simp only [repeated, Program.instructions_append, Nat.add_assoc]

theorem restart_instructions (s : List Ty) :
    (restart (Prim := Prim) s).instructions = 5 := rfl

theorem repeated_instructions (p : Prim .base .base) (s : List Ty) :
    (repeated p s).instructions = 43 := by
  rw [repeated_instructions_add, selected_instructions, restart_instructions]

theorem repeated_correct {B : Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (p : Prim .base .base) (s : List Ty) (x : B) (z : Stack B s) :
    run meaning (repeated p s) (((), x), z) = ((meaning p x, x), z) := by
  rw [repeated, run_append, selected_correct, run_append]
  change run meaning (selected p s) (((), x), z) = _
  exact selected_correct meaning p s x z

def generatedTwice (s : List Ty) :
    Program Primitive (context [.base]) s (.prod .base .base) s :=
  repeated token s

#print axioms selected_eq_compile
#print axioms selected_correct
#print axioms selected_instructions
#print axioms repeated_eq_compile
#print axioms repeated_instructions_add
#print axioms repeated_instructions
#print axioms repeated_correct

end RealizationAuthorTrial.SB
