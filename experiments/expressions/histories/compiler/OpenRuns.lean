import Closures

/-! Supply all free slots by variables. Neither compiler needs the input bits at compile time. -/
namespace HistoryCompiler
open Branches FirstOrderCompiler

def ctx : Nat → Ctx
  | 0 => []
  | n+1 => .base :: ctx n

/-- Match the address directly. Building a function at each depth
made the older-slot control costly under the Lean interpreter. -/
def slot : (n : Nat) → Fin n → Var (ctx n) .base
  | 0, i => Fin.elim0 i
  | _+1, ⟨0, _⟩ => .here
  | n+1, ⟨i+1, h⟩ => .there (slot n ⟨i, Nat.lt_of_succ_lt_succ h⟩)

def env : {n : Nat} → (Fin n → Bool) → Val Runs (context (ctx n))
  | 0, _ => ()
  | _+1, v => (env (v ∘ Fin.succ),singleton (v 0))

def args (n : Nat) : Slots n (ctx n) := fun i => .var (slot n i)

theorem pure_env (event : Bool → List Bool) (v : Fin n → Bool) :
    Pure event (env v) (args n) v := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (v ∘ Fin.succ) i

def bytecode (event : Bool → List Bool) (p : P n) :=
  (compile (StackMachine.target Op (operations event)) (lower p (args n))).code []

def invoke (event : Bool → List Bool) (p : P n) (v : Fin n → Bool) :=
  (StackMachine.run (operations event) (bytecode event p) (env v,())).1

theorem invoke_eq (event : Bool → List Bool) (p : P n) (v : Fin n → Bool) :
    invoke event p v = run event p v :=
  congrArg Prod.fst (execute event p _ _ v (pure_env event v) [] ())

end HistoryCompiler

namespace HistoryClosures
open Branches CategoricalCompiler
open HistoryCompiler (singleton)

def ctx : Nat → Ctx
  | 0 => []
  | n+1 => .base :: ctx n

def args : (n : Nat) → Slots n (ctx n)
  | 0 => Fin.elim0
  | n+1 => add (args n)

def env : {n : Nat} → (Fin n → Bool) → Val Runs (context (ctx n))
  | 0, _ => ()
  | _+1, v => (env (v ∘ Fin.succ),singleton (v 0))

theorem pure_env (v : Fin n → Bool) : Pure (env v) (args n) v := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (v ∘ Fin.succ) i

def code (p : P n) := compile (rawTarget Op) (lower p (args n))

def invoke (event : Bool → List Bool) (p : P n) (v : Fin n → Bool) :=
  CategoricalCompiler.run (operations event) (code p) (env v)

theorem invoke_eq (event : Bool → List Bool) (p : P n) (v : Fin n → Bool) :
    invoke event p v = HistoryCompiler.invoke event p v :=
  (execute event p _ _ v (pure_env v)).trans (HistoryCompiler.invoke_eq event p v).symm

end HistoryClosures
