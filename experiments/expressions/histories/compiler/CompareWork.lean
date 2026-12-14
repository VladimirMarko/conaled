import Inversion
import Invocation
import ClosureWork
import RunControl

namespace HistoryCost
open Branches HistoryCompiler

def original (p : P n) (v : Fin n → Bool) := metered (lower p (args n)) (env v)
def improved (p : P n) (v : Fin n → Bool) := metered (reuse p (args n)) (env v)

theorem same_results (p : P n) (v : Fin n → Bool) :
    (original p v).1.1 = run full p v ∧
    (improved p v).1.1 = run full p v ∧
    (measureClosures full p v).1 = run full p v := by
  unfold original improved metered
  rw [(trace_eq _ _ _).1, (trace_eq _ _ _).1, stack_reuse, execute full p _ _ _ (pure_env full v)]
  exact ⟨rfl, rfl, measure_eq _ _ _⟩

def line (p : P n) (v : Fin n → Bool) :=
  let x := original p v
  let y := improved p v
  let z := measureClosures full p v
  (x.1.1.length, sites (HistoryClosures.code p), x.2, y.2, z.2, x.1.1 == y.1.1 && y.1.1 == z.1)

def report (d : Nat) :=
  [line (chain d) Fin.elim0, line (live (k := 0) d) (fun _ => true),
    line (mixed d) Fin.elim0, line (flipChain (k := 0) d) (fun _ => true)]

open HistoryTest in
example : (improved dropped Fin.elim0).1.1 = [] ∧
    (improved (.seq offered (.branch 0 .fail (.emit true))) Fin.elim0).1.1 = onePublic := by
  decide +kernel

example (d : Nat) (b : Bool) :
    (improved (live (k := 0) d) (fun _ => b)).1.1 =
      List.replicate (2^d) ([b], true) := by
  rw [(same_results _ _).2.1, live_runs]

open FirstOrderCompiler in
theorem count_improved (p : P n) (v : Fin n → Bool) :
    (improved p v).2.calls = HistoryCompiler.sites (reuse p (args n)) ∧
    (improved p v).2.calls ≤ budget p := by
  unfold improved metered
  rw [(trace_eq _ _ _).2]
  exact ⟨StackMachine.Traversal.calls_compile _ _ _, stack_bound _ _ _⟩

example (d : Nat) (v : Fin (n+1) → Bool) :
    (improved (live d) v).2.calls = 2*d + 3 ∧
    (measureClosures full (live d) v).2.invokes + 2 = 2 * 2^d :=
  ⟨(count_improved _ _).1.trans (live_sites d _ rfl), (live_compiled d v).2⟩

example (d : Nat) (b : Bool) :
    let v := fun _ : Fin 1 => b
    (improved (flipChain d) v).1.1 = [([toggle d b], true)] ∧
      (improved (flipChain d) v).2.calls + 6 = 9 * 2^d := by
  dsimp only
  rw [(same_results _ _).2.1, single_flip, (count_improved _ _).1, flip_sites]
  exact ⟨rfl, rfl⟩

def twoWords : P 0 := .seq (.alt (.emit false) (.emit true)) (.emit true)

theorem single_site_count (d : Nat) (v : Fin n → Bool) :
    (improved (chain d) v).2.calls = 2*d + 1 :=
  (count_improved _ _).1.trans (chain_sites d _)

example (d : Nat) :
    sites (HistoryClosures.code (live (k := 0) d)) = 2*d + 3 :=
  stored_live d _

example (d : Nat) (v : Fin n → Bool) :
    (improved (mixed d) v).2.calls + 4 = 5 * 2^d := by
  rw [(count_improved _ _).1, mixed_sites]

/- Outside the pure-slot contract the original lowering computes two
successes, but reusing the impure argument as a slot would give four. -/
open FirstOrderCompiler in
example :
    let p : P 1 := .seq (.read 0) (.read 0)
    let input : Val Runs (context (ctx 1)) := ((), [([], false), ([], true)])
    (eval (operations full) (lower p (args 1)) input).length = 2 ∧
    (eval (operations full) (reuse p (args 1)) input).length = 4 := by
  decide +kernel

example : (improved twoWords Fin.elim0).1.1 = [([false, true], true), ([true, true], true)] ∧
    (improved twoWords Fin.elim0).2.copied = 2 := by decide +kernel

#eval report 3
#eval report 8
#eval line twoWords Fin.elim0
#eval line (.seq .fail (chain 4)) Fin.elim0

end HistoryCost
