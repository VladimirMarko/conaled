import Scale

namespace HistoryBlocks
open Branches HistoryCompiler

open FirstOrderCompiler StackMachine

/-- Selecting the tested arm preserves the attempt. Demand pruning
then discards it together with the entire rejecting sequence. -/
theorem attempted :
    executed (simplify .path (impossible 0) .empty) (fun _ => false) = [true] ∧
    executed (reduce .path (impossible 0)) (fun _ => false) = [] := by
  rw [(simplify_spec _ _ _ _ (Facts.fresh _)).2]
  decide +kernel

/-- The repeated test chooses the same event twice. Keep both results
and the arbitrary stack below them. -/
theorem repeated (m : Mode) (s : List Ty) (z : Stack Runs s) :
    (HistoryBlocks.lower m (reduce .path
      (.branch 0 .fail (.branch 0 .fail (.alt (.emit false) (.emit false))) : P 1)) s true).run
        full (env (fun _ => true), z) = ([([false],true), ([false],true)], z) := by
  rw [reduce_correct]
  rfl

def measure (p : P n) (v : Fin n → Bool) :=
  ((nodes p, addresses p, charge .adjacent p 0, charge .path p 0),
    row (early (optimize p)) v, row (reduce .adjacent p) v, row (reduce .path p) v)

#eval measure (impossible 8) (fun _ => true)
#eval measure (buried 8) (fun _ => false)
#eval measure (aliasConflict 8) (fun _ => false)
#eval measure (mixed 8) (fun _ : Fin 1 => false)
#eval measure (delayed 8) (fun _ => false)
#eval measure (delayed 8) (fun _ => true)
#eval [false, true].flatMap fun a =>
  [false, true].map fun b => measure (gated 8) (fun i => if i == 0 then a else b)
#eval measure (guards (List.finRange 32)) (fun _ => true)
#eval measure (guards (List.finRange 32)) (fun _ => false)

end HistoryBlocks
