import Closures
import SquareKit.ClosurePersistence

/-! Compare static primitive occurrences for one family. Every input program
has one successful history. No model of list processing time is assumed. -/
namespace HistoryCost
open Branches

def chain : (d : Nat) → {n : Nat} → P n
  | 0, _ => .emit true
  | d+1, _ => .seq (.pure false) (chain d)

theorem one (d : Nat) (v : Fin n → Bool) : run full (chain d) v = onePublic := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [chain,run]
    change (run full (chain d) (extend v false)).map _ ++ [] = _
    rw [ih]
    rfl

section
open FirstOrderCompiler HistoryCompiler Resources.FoldCompiler
open StackMachine.Traversal (calls calls_compile)

def emission : {a b : Ty} → Op a b → Nat
  | _, _, .emit _ => 1
  | _, _, _ => 0

theorem emitted_sites (d : Nat) (u : Slots n Γ) :
    bodyCost emission (lower (chain d) u) = 2^d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [chain, lower, HistoryCompiler.bind, bodyCost, emission, ih, pow_succ]
    omega

theorem doubled (d : Nat) (u : Slots n Γ) :
    bodyCost (fun _ => 1) (lower (chain d) u) + 2 = 3 * 2^d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [chain,lower,HistoryCompiler.bind,bodyCost,pow_succ]
    have hf := ih (add u false)
    have ht := ih (add u true)
    omega

theorem stack_calls (d : Nat) (u : Slots n Γ) (s : List Ty) :
    calls ((compile (StackMachine.target Op (operations full)) (lower (chain d) u)).code s) + 2 =
      3 * 2^d := by
  rw [calls_compile]
  exact doubled d u

end

section
open CategoricalCompiler HistoryClosures SquareKit.ClosurePersistence

def sites : Code Op a b → Nat
  | .comp g f | .pair g f | .copair g f => sites g + sites f
  | .curry f => sites f
  | .primitive _ => 1
  | _ => 0

theorem closure_sites (d : Nat) (u : Slots n Γ) :
    sites (compile (rawTarget Op) (lower (chain d) u)) = 2*d + 1 := by
  induction d generalizing n Γ with
  | zero => rfl
  | succ d ih =>
    change 1 + (1 + sites (compile (rawTarget Op) (lower (chain d) (add u)))) = _
    rw [ih]
    omega

theorem closure_cells (d : Nat) (u : Slots n Γ) :
    codeCells (compile (rawTarget Op) (lower (chain d) u)) = 7*d + 3 := by
  induction d generalizing n Γ with
  | zero => rfl
  | succ d ih =>
    change 2 + (4 + (1 + codeCells (compile (rawTarget Op) (lower (chain d) (add u))))) = _
    rw [ih]
    omega
end

end HistoryCost
