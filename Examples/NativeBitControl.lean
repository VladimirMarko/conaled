import Examples.NativeBitDomain
import Applications.Stack.Flow
import Applications.Stack.Retain

namespace SquareKit.NativeBit.Semantics.Feeds
open FirstOrderCompiler FlagPacket StackMachine

variable {tail : List Ty}

def flagTest (x : Nat) := decide (x ≠ 0)

@[simp] theorem flag_input (b : Bool) : flagTest (bit b) = b := by cases b <;> rfl

def branchCode (tail : List Ty) : Policy → Flow Prim (context Args) tail Fields tail
  | .keep => .block (code .keep tail)
  | .zero => .block (code .zero tail)
  | .ifSet y n => .seq (.block (StackMachine.retain (Γ := Args) (.var .here) tail))
      (.branch (branchCode tail y) (branchCode tail n))

def pack (r : Data) : Val Nat (context Args) := (((), r.1), bit r.2)

theorem eager (p : Policy) (r : Data) (z : Stack Nat tail) :
    StackMachine.run interpret (code p tail) (pack r, z) = (fields p r, z) := by
  rw [pack, FlagPacket.execute]
  unfold LanguagePacket.fields direct fields payload pick
  rw [answer_eq]

theorem branching (p : Policy) (r : Data) (z : Stack Nat tail) :
    let y := (branchCode tail p).execute interpret flagTest (pack r, z)
    y.1 = (fields p r, z) ∧ y.2.route = route p r ∧ y.2.marks = [] := by
  induction p with
  | keep | zero => exact ⟨eager _ r z, rfl, rfl⟩
  | ifSet y n hy hn =>
    simp only [branchCode, Flow.execute, Flow.Log.thenDo, Flow.Log.turn,
      List.nil_append] at *
    rcases r with ⟨x, b⟩
    cases b
    · exact ⟨hn.1, congrArg (false :: ·) hn.2.1, hn.2.2⟩
    · exact ⟨hy.1, congrArg (true :: ·) hy.2.1, hy.2.2⟩

abbrev Three : Ctx := .base :: Args
abbrev Num := FirstOrderCompiler.Term Prim Three .base

def increment : Nat → Num
  | 0 => .var (.there (.there .here))
  | n+1 => .prim (.old .succ) (increment n)

def flag : Switch → Num
  | .original => .var (.there .here)
  | .fresh => .var .here
  | .lit false => .prim .zero .unit
  | .lit true => .prim (.old .succ) (.prim .zero .unit)

def prepare (n : Nat) (s : Switch) : FirstOrderCompiler.Term Prim Three (context Args) :=
  .pair (.pair .unit (increment n)) (flag s)

def runtime (x : Nat) (a b : Bool) : Val Nat (context Three) := (pack (x, a), bit b)

theorem prepares (n : Nat) (s : Switch) (x : Nat) (a b : Bool) :
    eval interpret (prepare n s) (runtime x a b) = pack (args n s x a b) := by
  have l : eval interpret (increment n) (runtime x a b) = x+n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change eval interpret (increment n) (runtime x a b) + 1 = _
      rw [ih, Nat.add_assoc]
  have f : eval interpret (flag s) (runtime x a b) = bit (s.select a b) := by
    cases s with
    | lit v => cases v <;> rfl
    | original | fresh => rfl
  change (((), eval interpret (increment n) (runtime x a b)),
    eval interpret (flag s) (runtime x a b)) = _
  rw [l, f]
  rfl

structure Plan where
  steps : Nat
  switch : Switch
  policy : Policy
  deriving DecidableEq

namespace Plan
variable (r : Plan)

def sourceBody := DependentTheoryMaps.Expr.subst (plug r.steps r.switch) (program r.policy)
def emitted := translate.act r.sourceBody
def typing := checked _ (supplyEnv r.steps r.switch) r.policy

theorem observed : readBody r.emitted = some r.policy :=
  read _ _

def supplied := args r.steps r.switch

theorem denotes (x : Nat) (a b : Bool) :
    (Split.extended packet pick).eval (assignment x a b) r.emitted =
      val (.number (payload r.policy (r.supplied x a b))) :=
  meaning _ _ _ _ (plug_eq x a b r.steps r.switch) _

def machine (tail : List Ty) : Flow Prim (context Three) tail Fields tail :=
  .seq (.block (compileCode (prepare r.steps r.switch) tail)) (branchCode tail r.policy)

theorem executed (x : Nat) (a b : Bool) (z : Stack Nat tail) :
    let y := (r.machine tail).execute interpret flagTest (runtime x a b, z)
    y.1 = (fields r.policy (r.supplied x a b), z) ∧ y.2.route = route r.policy (r.supplied x a b) ∧
      (Split.extended packet pick).eval (assignment x a b) r.emitted = val (.number y.1.1.2) := by
  simp only [machine, Flow.execute, Flow.Log.thenDo,
    List.nil_append, supplied]
  rw [compileCode_correct interpret (prepare r.steps r.switch) tail (runtime x a b) z, prepares]
  have h := branching r.policy (args r.steps r.switch x a b) z
  exact ⟨h.1, h.2.1, by rw [h.1]; exact r.denotes x a b⟩

def eagerCode (tail : List Ty) :=
  (compileCode (prepare r.steps r.switch) tail).append (code r.policy tail)

theorem original_target (x : Nat) (a b : Bool) (z : Stack Nat tail) :
    StackMachine.run interpret (r.eagerCode tail) (runtime x a b, z) =
      (fields r.policy (r.supplied x a b), z) := by
  rw [eagerCode, run_append, compileCode_correct, prepares, eager]
  rfl

end Plan

end SquareKit.NativeBit.Semantics.Feeds
