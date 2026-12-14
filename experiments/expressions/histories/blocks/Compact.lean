import Inversion
import Packed
import Stored
import ReuseOrder

namespace HistoryBlocks
open Branches HistoryCompiler FirstOrderCompiler StackMachine

theorem address_eq (e : Bool → List Bool) (m : Mode) (p : P n) (s : List Ty)
    (x : Val Runs (Env n) × Stack Runs s) :
    (HistoryBlocks.lower m p s true).execute e x = (HistoryBlocks.lower m p s).execute e x := by
  rw [← Block.execute_expand, expands]

theorem packed_correct (e : Bool → List Bool) (m : Mode) (p : P n)
    (v : Fin n → Bool) (s : List Ty) (z : Stack Runs s) :
    (HistoryBlocks.lower m p s true).run e (env v, z) = (Branches.run e p v, z) := by
  unfold Block.run
  rw [address_eq]
  exact correct e m p v s z

theorem live_size (d k : Nat) : stored (live d (k := k)) = 39 * d + 17 := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    change 27 + stored (live d (k := k+1)) + 12 = _
    rw [ih]
    omega

theorem flip_size (d k : Nat) : stored (flipChain d (k := k)) = 29 * d + 17 := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    change 17 + stored (flipChain d (k := k+1)) + 12 = _
    rw [ih]
    omega

theorem mixed_size (d k : Nat) : stored (mixed d (n := k)) = 41 * d + 4 := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    change 29 + stored (mixed d (n := k+1)) + 12 = _
    rw [ih]
    omega

def invoke (e : Bool → List Bool) (m : Mode) (p : P n) (v : Fin n → Bool) :=
  (HistoryBlocks.lower m p []).execute e (env v, ())

theorem invoked (e : Bool → List Bool) (m : Mode) (p : P n) (v : Fin n → Bool) :
    (invoke e m p v).1.1 = Branches.run e p v :=
  congrArg Prod.fst (correct e m p v [] ())

theorem hide_eq (m : Mode) (p : P n) (v : Fin n → Bool) :
    hide (invoke full m p v).1.1 = (invoke visible m p v).1.1 := by
  rw [invoked, invoked, preserves]

theorem old_eq (m : Mode) (p : P n) (v : Fin n → Bool) :
    (invoke full m p v).1.1 = HistoryCompiler.invoke full p v := by
  rw [invoked, HistoryCompiler.invoke_eq]

theorem live_count (m : Mode) (d : Nat) (v : Fin (k+1) → Bool) :
    (invoke full m (live d) v).1.1.length = 2^d := by
  rw [invoked, live_runs, List.length_replicate]

theorem flip_answer (m : Mode) (d : Nat) (v : Fin (k+1) → Bool) :
    (invoke full m (flipChain d) v).1.1 = [([toggle d (v 0)], true)] := by
  rw [invoked, single_flip]

def select : P 2 := .seq (.branch 0 (.read 1) (.read 0))
  (.seq (.emit true) (.read 1))

theorem selection (m : Mode) (v : Fin 2 → Bool) :
    (invoke full m select v).1.1 = [([true], if v 0 then v 0 else v 1)] := by
  rw [invoked, select, Branches.run, Branches.run]
  split <;> rfl

def dead : P 1 := .seq .fail (live 5)
example (m : Mode) (v : Fin 1 → Bool) : (invoke full m dead v).1.1 = [] := by
  rw [invoked]
  rfl

end HistoryBlocks
