import Specialize
import Compiler

/-! Keep one body under a lambda. The bind primitive calls that closure
on each returned Boolean, represented by a singleton success. -/
namespace HistoryClosures
open CategoricalCompiler Branches
open HistoryCompiler (singleton pick_one)

inductive Op : Ty → Ty → Type where
  | bit (b : Bool) : Op .unit .base
  | emit (b : Bool) : Op .unit .base
  | fail : Op .unit .base
  | alt : Op (.prod .base .base) .base
  | pick : Op (.prod .base (.prod .base .base)) .base
  | bind : Op (.prod .base (.arr .base .base)) .base

def operations (event : Bool → List Bool) : {a b : Ty} → Op a b → Val Runs a → Val Runs b
  | _, _, .bit b, _ => singleton b
  | _, _, .emit b, _ => [(event b,true)]
  | _, _, .fail, _ => []
  | _, _, .alt, x => x.1 ++ x.2
  | _, _, .pick, x => switchRuns x.1 x.2.1 x.2.2
  | _, _, .bind, x => joinRuns x.1 (fun b => x.2 (singleton b))

abbrev Slots (n : Nat) (Γ : Ctx) := Fin n → Var Γ .base
def add (u : Slots n Γ) : Slots (n+1) (.base :: Γ) :=
  Fin.cases .here (fun i => .there (u i))

def lower : {n : Nat} → {Γ : Ctx} → P n → Slots n Γ → Term Op Γ .base
  | _, _, .pure b, _ => .prim (.bit b) .unit
  | _, _, .read i, u => .var (u i)
  | _, _, .emit b, _ => .prim (.emit b) .unit
  | _, _, .fail, _ => .prim .fail .unit
  | _, _, .alt p q, u => .prim .alt (.pair (lower p u) (lower q u))
  | _, _, .branch i p q, u => .prim .pick (.pair (.var (u i)) (.pair (lower p u) (lower q u)))
  | _, _, .seq p q, u => .prim .bind (.pair (lower p u) (.lam (lower q (add u))))

def Pure (ρ : Val Runs (context Γ)) (u : Slots n Γ) (v : Fin n → Bool) :=
  ∀ i, lookup (B := Runs) (u i) ρ = singleton (v i)

theorem extend_env {ρ : Val Runs (context Γ)} {u : Slots n Γ} {v : Fin n → Bool}
    (h : Pure ρ u v) (b : Bool) : Pure (ρ,singleton b) (add u) (extend v b) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact h i

theorem agrees (event : Bool → List Bool) (p : P n) (u : Slots n Γ)
    (ρ : Val Runs (context Γ)) (v : Fin n → Bool) (h : Pure ρ u v) :
    eval (operations event) (lower p u) ρ = Branches.run event p v := by
  induction p generalizing Γ with
  | read i => exact h i
  | pure | emit | fail => rfl
  | alt p q ih jh =>
    simp only [lower, eval, operations, ih u ρ v h, jh u ρ v h, Branches.run]
  | branch i p q ih jh =>
    simp only [lower, eval, operations, h i, ih u ρ v h, jh u ρ v h, pick_one, Branches.run]
  | seq p q ih jh =>
    simp only [lower, eval, operations, ih u ρ v h, Branches.run]
    exact congrArg (joinRuns _) (funext fun b => jh _ _ _ (extend_env h b))

theorem execute (event : Bool → List Bool) (p : P n) (u : Slots n Γ)
    (ρ : Val Runs (context Γ)) (v : Fin n → Bool) (h : Pure ρ u v) :
    CategoricalCompiler.run (operations event) (compile (rawTarget Op) (lower p u)) ρ =
      Branches.run event p v :=
  (compile_sound _ (rawSound (operations event)) (lower p u) ρ).trans (agrees event p u ρ v h)

end HistoryClosures
