import Examples.DependentPairSharedClient
import Applications.Stack.Machine

namespace SquareKit.LanguagePacket
open DependentTheoryMaps DependentPairTheoryTransport DependentPairSharedFragment
open FirstOrderCompiler

def fields (x : Packet) : Nat × Nat := (x.1, x.2.val)

def recover (x : Nat × Nat) : Option Packet :=
  if h : x.2 < x.1 + 2 then some ⟨x.1, ⟨x.2, h⟩⟩ else none

theorem recover_fields (x : Packet) : recover (fields x) = some x := by
  simp [fields, recover, x.2.isLt]

example : recover (6,0) = some DependentPairSharedClient.wrongAnswer := by rfl
example : recover (6,8) = none := by rfl

inductive Op : Ty → Ty → Type
  | succ : Op .base .base
  | twice : Op .base .base

def denote : {a b : Ty} → Op a b → Val Nat a → Val Nat b
  | _, _, .succ, n => n+1
  | _, _, .twice, n => 2*n

def layout : Tag → Ty
  | .index => .base
  | .packet | .second => .prod .base .base

def encode : (t : Tag) → t.Value → Val Nat (layout t)
  | .index, n => n
  | .packet, x => fields x
  | .second, x => fields x

abbrev Unary := Term Op [.base]

/-- Only this constructor forces the two components to agree. -/
def construct (n : Unary .base) : Unary (.prod .base .base) :=
  .letE (.prim .succ n) (.pair (.var .here) (.var .here))

def lower : {p : Phase} → {t : Tag} → Code p t → Unary (layout t)
  | _, _, .load _ => .var .here
  | _, _, .successor c => .prim .succ (lower c)
  | _, _, .double c => .prim .twice (lower c)
  | _, _, .pair c | _, _, .etaPair c | _, _, .pack c => construct (lower c)
  | _, _, .project c | _, _, .etaProject c | _, _, .split c => lower (t := .packet) c

theorem lower_correct {p t} (c : Code p t) (n : Nat) :
    eval denote (lower c) ((), n) = encode t (c.run (fun _ => n)) := by
  induction c with
  | load => rfl
  | successor _ ih => exact congrArg (fun k : Nat => k+1) ih
  | double _ ih => exact congrArg (fun k : Nat => 2*k) ih
  | pair _ ih | etaPair _ ih | pack _ ih =>
    exact congrArg (fun k : Nat => (k+1,k+1)) ih
  | project _ ih | etaProject _ ih => exact ih
  | split c ih =>
    simp only [Code.run]
    exact ih

abbrev Input := IndexTerm SingleV

def emitted (e : Input) :=
  compileCode (translate (q := .target) (translate (q := .extended) (secondProof .source e)))

def program (e : Input) (s : List Ty) :=
  (compile (StackMachine.target Op denote) (lower (emitted e))).code s

theorem execute (e : Input) (n : Nat) {s} (z : StackMachine.Stack Nat s) :
    StackMachine.run denote (program e s) (((), n), z) =
      (fields (selected (e.meaning (fun _ => n))), z) := by
  unfold program
  rw [StackMachine.compile_correct, lower_correct]
  unfold emitted
  rw [(DependentPairSharedClient.compiled_image _ _).2.2, meaning_expected]
  rfl

def result (e : Input) (n : Nat) : Option Packet :=
  recover (StackMachine.run denote (program e []) (((), n), ())).1

theorem replay (e : Input) (n : Nat) :
    result e n = some (selected (e.meaning (fun _ => n))) := by
  unfold result
  rw [execute]
  exact recover_fields _

example : result (.successor (.double (.var m))) 2 =
    some DependentPairSharedClient.answer := replay _ _

example : result (.double (.successor (.var m))) 2 =
    some ⟨7, ⟨7, by decide⟩⟩ := replay _ _

end SquareKit.LanguagePacket
