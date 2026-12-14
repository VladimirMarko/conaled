import Reuse
import Expansion

namespace HistoryCompiler
open Branches FirstOrderCompiler Resources.FoldCompiler

def sites (p : Code Γ) := bodyCost (fun _ => 1) p

theorem shared_sites (x y : Code Γ) : sites (share x y) = sites x + sites y + 1 := rfl

def Cheap (u : Slots n Γ) := ∀ i, sites (u i) ≤ 1

theorem Cheap.supply {u : Slots n Γ} (h : Cheap u) (x : Origin n) :
    Cheap (HistoryCompiler.supply u x) := by
  intro i
  cases i using Fin.cases with
  | zero => cases x with
    | const => exact Nat.le_refl _
    | slot i => exact h i
  | succ i => exact h i

/-- The only doubling in the recurrence is the body of an unresolved bind. -/
def budget : {n : Nat} → P n → Nat
  | _, .seq p q => budget p + (if predict p = .unknown then 2 else 1) * budget q + 1
  | _, .alt p q => budget p + budget q + 1
  | _, .branch _ p q => budget p + budget q + 2
  | _, _ => 1

theorem cost_le (p : P n) (u : Slots n Γ) (h : Cheap u) : sites (reuse p u) ≤ budget p := by
  induction p with
  | fail | emit | pure => exact Nat.le_refl _
  | read i => exact h i
  | alt p q ih jh =>
    change sites (reuse p u) + sites (reuse q u) + 1 ≤ budget p + budget q + 1
    exact Nat.add_le_add_right (Nat.add_le_add (ih u h) (jh u h)) _
  | branch i p q ih jh =>
    change sites (u i) + (sites (reuse p u) + sites (reuse q u)) + 1 ≤ budget p + budget q + 2
    have := h i
    have := ih u h
    have := jh u h
    omega
  | seq p q ih jh =>
    rw [reuse, budget]
    have k := ih u h
    cases predict p with
    | empty =>
      change 1 ≤ _ + 1
      omega
    | fixed x =>
      simp only [shared_sites, reduceCtorEq, ite_false, one_mul]
      have := jh _ (h.supply x)
      omega
    | unknown =>
      change sites (reuse p u) + (sites (reuse q (add u false)) +
        sites (reuse q (add u true))) + 1 ≤ budget p + 2 * budget q + 1
      have hf : sites (reuse q (add u false)) ≤ _ := jh _ (h.supply (.const false))
      have ht : sites (reuse q (add u true)) ≤ _ := jh _ (h.supply (.const true))
      omega

open StackMachine.Traversal (calls calls_compile)

theorem stack_bound (event : Bool → List Bool) (p : P n) (s : List Ty) :
    calls ((compile (StackMachine.target Op (operations event)) (reuse p (args n))).code s) ≤
      budget p := by
  rw [calls_compile]
  exact cost_le p _ (fun _ => Nat.zero_le _)

theorem chain_sites (d : Nat) (u : Slots n Γ) :
    sites (reuse (HistoryCost.chain d) u) = 2*d + 1 := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [HistoryCost.chain, reuse, predict, shared_sites, ih]
    have lit : sites (.prim (.bit false) (.unit (Γ := Γ))) = 1 := rfl
    rw [lit]
    omega

/-- Read a live bit through every new binder, with duplicate successes. -/
def live : (d : Nat) → {k : Nat} → P (k+1)
  | 0, _ => .branch 0 (.emit false) (.emit true)
  | d+1, _ => .seq (.alt (.read 0) (.read 0)) (live d)

theorem live_sites (d : Nat) (u : Slots (n+1) Γ) (h : sites (u 0) = 0) :
    sites (reuse (live d) u) = 2*d + 3 := by
  induction d generalizing n with
  | zero =>
    change sites (u 0) + (1 + 1) + 1 = _
    rw [h]
  | succ d ih =>
    change sites (share (.prim .alt (.pair (u 0) (u 0)))
      (reuse (live d) (supply u (.slot 0)))) = _
    rw [shared_sites, ih (supply u (.slot 0)) h]
    change sites (u 0) + sites (u 0) + 1 + _ + 1 = _
    omega

theorem live_runs (d : Nat) (v : Fin (n+1) → Bool) :
    run full (live d) v = List.replicate (2^d) ([v 0], true) := by
  induction d generalizing n with
  | zero =>
    rw [live, run]
    cases v 0 <;> rfl
  | succ d ih =>
    simp only [live, run, joinRuns, List.cons_append, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ih, List.map_replicate]
    rw [pow_succ, Nat.mul_two, List.replicate_add]
    rfl

/-- For unknown prefixes both specializations remain, even for an unused slot. -/
def mixed : (d : Nat) → {n : Nat} → P n
  | 0, _ => .emit true
  | d+1, _ => .seq (.alt (.pure false) (.pure true)) (mixed d)

theorem mixed_sites (d : Nat) (u : Slots n Γ) :
    sites (reuse (mixed d) u) + 4 = 5 * 2^d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    change (3 + (sites (reuse (mixed d) (add u false)) +
      sites (reuse (mixed d) (add u true))) + 1) + 4 = _
    rw [pow_succ]
    have a := ih (add u false)
    have b := ih (add u true)
    omega

end HistoryCompiler
