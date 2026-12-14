import Bound
namespace HistoryCompiler
open Branches FirstOrderCompiler

/-- Reverse the live bit at every step. The final test emits its latest value. -/
def flipChain : (d : Nat) → {k : Nat} → P (k+1)
  | 0, _ => .branch 0 (.emit false) (.emit true)
  | d+1, _ => .seq (.branch 0 (.pure true) (.pure false)) (flipChain d)

def toggle : Nat → Bool → Bool
  | 0, b => b
  | n+1, b => toggle n (!b)

theorem single_flip (d : Nat) (v : Fin (k+1) → Bool) :
    run full (flipChain d) v = [([toggle d (v 0)], true)] := by
  induction d generalizing k with
  | zero =>
    rw [flipChain, run]
    cases v 0 <;> rfl
  | succ d ih =>
    rw [flipChain, run, run]
    cases v 0 <;> simp only [ite_true, Bool.false_eq_true, ite_false, run, joinRuns,
      List.flatMap_cons, List.flatMap_nil, ih] <;> rfl

/-- The assignment for the newest slot costs one call after specialization. -/
theorem literal_flip (d : Nat) (u : Slots (k+1) Γ) (h : sites (u 0) = 1) :
    sites (reuse (flipChain d) u) + 5 = 9 * 2^d := by
  induction d generalizing k with
  | zero =>
    change sites (u 0) + (1+1) + 1 + 5 = _
    rw [h]
    rfl
  | succ d ih =>
    change sites (u 0) + (1+1) + 1 + (sites (reuse (flipChain d) (add u false)) +
      sites (reuse (flipChain d) (add u true))) + 1 + 5 = _
    have l := ih (add u false) rfl
    have r := ih (add u true) rfl
    rw [pow_succ]
    omega

theorem flip_sites (d : Nat) (k : Nat) :
    sites (reuse (flipChain d) (args (k+1))) + 6 = 9 * 2^d := by
  cases d with
  | zero => rfl
  | succ d =>
    let u := args (k+1)
    change 3 + (sites (reuse (flipChain d) (add u false)) +
      sites (reuse (flipChain d) (add u true))) + 1 + 6 = _
    have l := literal_flip d (add u false) rfl
    have r := literal_flip d (add u true) rfl
    rw [pow_succ]
    omega

end HistoryCompiler
