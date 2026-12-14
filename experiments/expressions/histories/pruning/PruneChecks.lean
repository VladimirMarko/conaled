import Correlated

namespace HistoryBlocks
open Branches HistoryCompiler

/-- Executed marks with one body call per successful prefix. Failed paths
still emit marks. This observer does not summarize successful words. -/
def executed : {n : Nat} → P n → (Fin n → Bool) → List Bool
  | _, .emit b, _ => [b]
  | _, .alt p q, v => executed p v ++ executed q v
  | _, .branch i p q, v => if v i then executed q v else executed p v
  | _, .seq p q, v =>
    executed p v ++ (run full p v).flatMap fun r => executed q (extend v r.2)
  | _, _, _ => []

def lost : P 0 := .seq (.emit true) .fail

theorem lost_mark : run full lost Fin.elim0 = run full (optimize lost) Fin.elim0 ∧
    executed lost Fin.elim0 ≠ executed (optimize lost) Fin.elim0 := by
  exact ⟨rfl, by decide +kernel⟩

theorem no_readback : ¬ ∃ f : Runs → List Bool,
    ∀ p : P 0, f (run full p Fin.elim0) = executed p Fin.elim0 := by
  rintro ⟨f,h⟩
  apply lost_mark.2
  rw [← h, ← h (optimize lost), lost_mark.1]

theorem rejected_steps (d : Nat) (v : Fin 1 → Bool) :
    (invoke full .remember (optimize (rejected d)) v).2.steps = 2 := rfl

theorem sparse_answer (d : Nat) (v : Fin 2 → Bool) :
    (invoke full .remember (optimize (sparse d)) v).1.1 = [([false],true)] := by
  rw [sparse_code, invoked]
  rfl

theorem gated_answer (d : Nat) (v : Fin 2 → Bool) :
    (invoke full .remember (optimize (gated d)) v).1.1 =
      if v 0 then [] else if v 1 then [([false],true)] else [] := by
  rw [gated_code, invoked]
  have hv : extend v false (2 : Fin 3) = v 1 := rfl
  have hz : extend v false (0 : Fin 3) = false := rfl
  cases h : v 0 <;> simp [run, h, joinRuns, hv, hz, full]

example : (invoke full .remember (optimize (.alt interleave interleave)) Fin.elim0).1.1 =
    [([false,true],true), ([false],true), ([true],true),
     ([false,true],true), ([false],true), ([true],true)] := by
  rw [invoked, optimize, prune_run, Mask.keep_all]
  rfl

def row (p : P n) (v : Fin n → Bool) :=
  let r := invoke full .remember p v
  (nodes p, (HistoryBlocks.lower .remember p [] true).size, r.1.1.length, r.2.steps,
    r.2.work.calls, r.2.work.invokes, r.2.work.scans, r.2.work.pairs, r.2.work.copied)

def comparison (p : P n) (v : Fin n → Bool) := (row p v, row (optimize p) v)

#eval [0,4,8,12].map fun d => comparison (rejected d) (fun _ => false)
#eval comparison (sparse 8) (fun _ => false)
#eval [false,true].flatMap fun a =>
  [false,true].map fun b => comparison (gated 8) (fun i => if i == 0 then a else b)
#eval comparison (mixed 8) (fun _ : Fin 1 => false)
#eval comparison (delayed 8) (fun _ => false)
#eval comparison (delayed 8) (fun _ => true)

end HistoryBlocks

namespace HistoryBlocks
open Branches HistoryCompiler FirstOrderCompiler StackMachine

theorem early_correct (e : Bool → List Bool) (m : Mode) (p : P n)
    (v : Fin n → Bool) (s : List Ty) (z : Stack Runs s) :
    (HistoryBlocks.lower m (early (optimize p)) s true).run e (env v, z) =
      (Branches.run e p v, z) := by
  rw [packed_correct, early_run, optimize, prune_run, Mask.keep_all]

theorem early_size (m : Mode) (p : P n) (s : List Ty) :
    (HistoryBlocks.lower m (early (optimize p)) s true).size ≤ 63 * nodes p := by
  apply (bound m _ _).trans
  rw [early_nodes, optimize]
  have := prune_nodes p .all
  omega

theorem delayed_early (d : Nat) : early (optimize (delayed d)) =
    .branch 1 .fail (.seq (early (mixed d)) (.emit false)) := by
  rw [delayed_code]
  rfl

theorem early_steps (d : Nat) (v : Fin 2 → Bool) (h : v 1 = false) :
    (invoke full .remember (early (optimize (delayed d))) v).2.steps = 9 := by
  rw [delayed_early]
  have bit : bitOf (HistoryCost.trace full (StackMachine.retain (args 2 1) [])
      (env v, ())).1.1.2 = v 1 := rfl
  simp only [invoke, HistoryBlocks.lower, Block.execute, Block.straightRun,
    Bool.false_eq_true, ite_false, bit, h]
  rfl

#eval row (early (optimize (delayed 8))) (fun _ => false)
#eval row (early (optimize (delayed 8))) (fun _ => true)
#eval row (early (optimize (impossible 8))) (fun _ => true)

end HistoryBlocks
