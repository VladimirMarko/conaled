import Branches
import SquareKit.FirstOrderComparison
import Applications.Stack.PrimitiveCalls

/-! Specialize a Boolean continuation twice, with ordered runs as the ground object. -/
namespace HistoryCompiler
open Branches FirstOrderCompiler

inductive Op : Ty → Ty → Type where
  | bit (b : Bool) : Op .unit .base
  | emit (b : Bool) : Op .unit .base
  | fail : Op .unit .base
  | alt : Op (.prod .base .base) .base
  | pick : Op (.prod .base (.prod .base .base)) .base

def singleton (b : Bool) : Runs := [([],b)]

def operations (event : Bool → List Bool) : {a b : Ty} → Op a b → Val Runs a → Val Runs b
  | _, _, .bit b, _ => singleton b
  | _, _, .emit b, _ => [(event b,true)]
  | _, _, .fail, _ => []
  | _, _, .alt, x => x.1 ++ x.2
  | _, _, .pick, x => switchRuns x.1 x.2.1 x.2.2

abbrev Code (Γ : Ctx) := Term Op Γ .base
abbrev Slots (n : Nat) (Γ : Ctx) := Fin n → Code Γ

def bind (x l r : Code Γ) : Code Γ := .prim .pick (.pair x (.pair l r))
def add (u : Slots n Γ) (b : Bool) : Slots (n+1) Γ :=
  Fin.cases (.prim (.bit b) .unit) u

def lower : {n : Nat} → P n → Slots n Γ → Code Γ
  | _, .pure b, _ => .prim (.bit b) .unit
  | _, .read i, u => u i
  | _, .emit b, _ => .prim (.emit b) .unit
  | _, .fail, _ => .prim .fail .unit
  | _, .alt p q, u => .prim .alt (.pair (lower p u) (lower q u))
  | _, .branch i p q, u => bind (u i) (lower p u) (lower q u)
  | _, .seq p q, u => bind (lower p u) (lower q (add u false)) (lower q (add u true))

def Pure (event : Bool → List Bool) (ρ : Val Runs (context Γ)) (u : Slots n Γ)
    (v : Fin n → Bool) := ∀ i, eval (operations event) (u i) ρ = singleton (v i)

theorem Pure.add_bit {event : Bool → List Bool} {ρ : Val Runs (context Γ)}
    {u : Slots n Γ} {v : Fin n → Bool} (h : Pure event ρ u v) (b : Bool) :
    Pure event ρ (add u b) (extend v b) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact h i

theorem pick_one (b : Bool) (l r : Runs) :
    switchRuns (singleton b) l r = if b then r else l := by
  simp [singleton,switchRuns,joinRuns]

theorem agrees (event : Bool → List Bool) (p : P n) (u : Slots n Γ)
    (ρ : Val Runs (context Γ)) (v : Fin n → Bool) (h : Pure event ρ u v) :
    eval (operations event) (lower p u) ρ = run event p v := by
  induction p with
  | read i => exact h i
  | pure | emit | fail => rfl
  | alt p q ih jh => simp only [lower, eval, operations, ih u v h, jh u v h, run]
  | branch i p q ih jh =>
    simp only [lower, bind, eval, operations, h i, ih u v h, jh u v h, pick_one, run]
  | seq p q ih jh =>
    simp only [lower, bind, eval, operations, ih u v h, jh _ _ (h.add_bit false),
      jh _ _ (h.add_bit true), run]
    exact Branches.split _ (fun b => run event q (extend v b))

theorem execute (event : Bool → List Bool) (p : P n) (u : Slots n Γ)
    (ρ : Val Runs (context Γ)) (v : Fin n → Bool) (h : Pure event ρ u v)
    (s : List Ty) (z : StackMachine.Stack Runs s) :
    StackMachine.run (operations event)
      ((compile (StackMachine.target Op (operations event)) (lower p u)).code s) (ρ,z) =
      (run event p v,z) := by
  rw [StackMachine.compile_correct, agrees event p u ρ v h]

end HistoryCompiler
