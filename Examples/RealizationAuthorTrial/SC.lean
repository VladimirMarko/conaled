import Applications.Stack.MeasuredRealization

namespace RealizationAuthorTrial.SC
open FirstOrderCompiler StackMachine

variable {Prim : Ty → Ty → Type}

def source (p : Prim .base .base) : Term Prim [.base] (.prod .base .base) :=
  .letE (.prim p (.var .here))
    (.pair (.var .here) (.var (.there .here)))

def selected (p : Prim .base .base) (s : List Ty) :
    Program Prim (context [.base]) s (.prod .base .base) s :=
  compileCode (source p) s

theorem selected_eq_compile {B : Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (p : Prim .base .base) (s : List Ty) :
    selected p s = (compile (target Prim meaning) (source p)).code s :=
  congrFun (compile_code_independent unitMeaning meaning (source p)) s

theorem selected_listing (p : Prim .base .base)
    (name : {a b : Ty} → Prim a b → String) (s : List Ty) :
    listing name (selected p s) =
      ["DUP", "SWAP", "PUSH", "SND", name p, "POP", "SWAP", "PUSH", "POP",
       "DUP", "SWAP", "PUSH", "FST", "SND", "POP", "SWAP", "PUSH", "SND", "POP"] := rfl

private theorem instructions_length
    (name : {a b : Ty} → Prim a b → String) (code : Program Prim a s b t) :
    code.instructions = (listing name code).length := by
  induction code with
  | nil => rfl
  | cons i code ih =>
    simp only [Program.instructions, listing, List.length_cons, ih, Nat.add_comm]

theorem selected_instructions (p : Prim .base .base) (s : List Ty) :
    (selected p s).instructions = 19 := by
  rw [instructions_length (fun _ => "P"), selected_listing]
  rfl

theorem selected_correct {B : Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (p : Prim .base .base) (s : List Ty) (x : B) (z : Stack B s) :
    run meaning (selected p s) (((), x), z) = ((meaning p x, x), z) :=
  compileCode_correct meaning (source p) s ((), x) z

/-- Project the original input and restore the source's singleton environment. -/
def restart (s : List Ty) :
    Program Prim (.prod .base .base) s (context [.base]) s :=
  .cons .snd (.cons .dup (.cons .push (.cons .terminal (.cons .pop .nil))))

theorem restart_correct {B : Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (s : List Ty) (y x : B) (z : Stack B s) :
    run meaning (restart s) ((y, x), z) = (((), x), z) := rfl

def twice (p : Prim .base .base) (s : List Ty) :
    Program Prim (context [.base]) s (.prod .base .base) s :=
  (selected p s).append ((restart s).append (selected p s))

theorem twice_composition (p : Prim .base .base) (s : List Ty) :
    twice p s = ((selected p s).append (restart s)).append (selected p s) :=
  (Program.append_assoc _ _ _).symm

theorem twice_instructions_add (p : Prim .base .base) (s : List Ty) :
    (twice p s).instructions =
      (selected p s).instructions + ((restart (Prim := Prim) s).instructions +
        (selected p s).instructions) := by
  simp only [twice, Program.instructions_append]

theorem twice_instructions (p : Prim .base .base) (s : List Ty) :
    (twice p s).instructions = 43 := by
  rw [twice_instructions_add, selected_instructions]
  rfl

theorem twice_correct {B : Type}
    (meaning : {a b : Ty} → Prim a b → Val B a → Val B b)
    (p : Prim .base .base) (s : List Ty) (x : B) (z : Stack B s) :
    run meaning (twice p s) (((), x), z) = ((meaning p x, x), z) := by
  rw [twice, run_append, selected_correct, run_append, restart_correct,
    selected_correct]

inductive Token : Ty → Ty → Type where
  | operation : Token .base .base

opaque token : Token .base .base := .operation

def opaqueCode (s : List Ty) := selected token s
def opaqueTwice (s : List Ty) := twice token s

end RealizationAuthorTrial.SC
