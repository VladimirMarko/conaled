import Backward

namespace HistoryBlocks
open Branches HistoryCompiler

theorem prune_run (e : Bool → List Bool) (p : P n) (d : Mask) (v : Fin n → Bool) :
    run e (prune p d).code v = d.keep (run e p v) := by
  induction p generalizing d with
  | fail => rfl
  | pure b =>
    cases h : d.get b <;> simp [prune, Slice.seed, Slice.drop, run, Mask.keep, h]
  | emit b =>
    cases h : d.get true <;> simp [prune, Slice.seed, Slice.drop, run, Mask.keep, h]
  | read i =>
    cases d with
    | mk l r =>
      cases l <;> cases r <;> cases h : v i <;>
        simp [prune, Slice.load, Slice.test, Slice.seed, Slice.drop, run, Mask.all,
          Mask.get, Mask.keep, h]
  | alt p q ih jh =>
    simp only [prune, Slice.combine, choice_run, run, ih, jh, Mask.keep, List.filter_append]
  | branch i p q ih jh =>
    simp only [prune, Slice.test, run]
    split <;> simp only [ih, jh]
  | seq p q ih jh =>
    have h : run e (.seq (prune p (prune q d).support).code (prune q d).code) v =
        d.keep (run e (.seq p q) v) := by
      rw [run, ih, run, Mask.keep_join]
      rw [Mask.skip _ _ _ (fun b hb => prune_sound q d e (extend v b)
        (by rw [newest_extend]; exact hb))]
      simp only [jh]
    rw [← h, prune]
    simp only [Slice.follow]
    split
    · rename_i he
      simp only [Slice.drop, run, ih, he, Mask.keep_none]
      rfl
    · rfl

def optimize (p : P n) := (prune p .all).code

open FirstOrderCompiler StackMachine

theorem optimized (e : Bool → List Bool) (m : Mode) (p : P n)
    (v : Fin n → Bool) (s : List Ty) (z : Stack Runs s) :
    (HistoryBlocks.lower m (optimize p) s true).run e (env v, z) = (Branches.run e p v, z) := by
  rw [packed_correct, optimize, prune_run, Mask.keep_all]

end HistoryBlocks
