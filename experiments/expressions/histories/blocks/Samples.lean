import Compact

namespace HistoryBlocks
open Branches HistoryCompiler

/-- The inversion example has linear packed storage at every depth. -/
theorem flip_packed (m : Mode) (d k : Nat) :
    (HistoryBlocks.lower m (flipChain d (k := k)) [] true).size ≤ 84 * d + 63 := by
  have size (n i : Nat) : nodes (flipChain n (k := i)) = 4 * n + 3 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      simp only [flipChain, nodes, ih]
      omega
  apply (bound m _ _).trans
  rw [size]
  omega

/-- On the exponentially branching live example both counters improve weakly,
independently of the initial assignment. -/
theorem live_work (d : Nat) (v : Fin (k+1) → Bool) :
    let a := (invoke full .remember (live d) v).2
    let b := (invoke full .repeatCall (live d) v).2
    a.steps ≤ b.steps ∧ a.work.invokes ≤ b.work.invokes :=
  ⟨(order full steps (live d) [] (env v, ())).2,
   (order full entries (live d) [] (env v, ())).2⟩

def interleave : P 0 :=
  .seq (.alt (.seq (.emit false) (.pure true)) (.alt (.pure false) (.pure true)))
    (.branch 0 (.emit false) (.emit true))

example (m : Mode) : (invoke full m interleave Fin.elim0).1.1 =
    [([false, true], true), ([false], true), ([true], true)] := by
  rw [invoked]
  rfl

def rejected (d : Nat) : P 1 := .seq (mixed d) .fail

theorem rejected_empty (m : Mode) (d : Nat) (v : Fin 1 → Bool) :
    (invoke full m (rejected d) v).1.1 = [] := by
  rw [invoked, rejected, run]
  simp [joinRuns, run]

def duplicated : P 1 := .seq (.alt (.read 0) (.read 0)) (.read 0)

example : (invoke full .repeatCall duplicated (fun _ => true)).2.work.invokes = 2 := by decide +kernel
example : (invoke full .remember duplicated (fun _ => true)).2.work.invokes = 1 := by decide +kernel
example : (invoke full .repeatCall duplicated (fun _ => true)).2.work.scans = 3 := by decide +kernel
example : (invoke full .remember duplicated (fun _ => true)).2.work.scans = 5 := by decide +kernel

def sample (p : P n) (v : Fin n → Bool) :=
  let a := invoke full .repeatCall p v
  let b := invoke full .remember p v
  (stored p, a.1.1.length, a.2, b.2)

#eval sample (live 8) (fun _ : Fin 1 => false)
#eval sample (flipChain 8) (fun _ : Fin 1 => false)
#eval sample (mixed 8) (fun _ : Fin 1 => false)
#eval sample dead (fun _ => false)
#eval sample select (fun i => i == 1)
#eval sample interleave Fin.elim0
#eval sample (rejected 8) (fun _ => false)

end HistoryBlocks
