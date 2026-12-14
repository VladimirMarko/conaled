import Examples.ForcedSource
import Examples.ForcedControls

/-! A label-only corner has an explanation but no executable source. -/
namespace SquareKit.FiniteTheory.Translation.Paths
open Completion FiniteGeneration

def cornerQuery (cache : Bool) :=
  query (enumerateExtended []) (enumerateCells 1 1) (extended quiet quiet) seed cache (0,1)

example : cornerQuery true = cornerQuery false := query_eq ..

def rootIsCorner {σ : Vocabulary} {n m : Nat} {s : Finset (Cell n m)} :
    FinitaryTerm (Option (Letter σ)) extendedWidth ↥s → Bool
  | .leaf _ => false
  | .node k _ => k.isNone

example : (cornerQuery false).map (fun t => rootIsCorner t.val) = some true :=
  by decide +kernel

example (cache : Bool) : ¬(recover quiet quiet seed cache (0,1)).isSome :=
  fun h => unattainable ((recover_iff quiet quiet seed cache (0,1)).mp h)

example : (recover basic changed ∅ false (0,2)).map
    (fun p => display (sourceOf p.val)) = some "@start(())" := by decide +kernel

example : (inputs (∅ : Finset (Cell 3 3))).ctx = [] := by decide +kernel

example : (recover changed small {(0,0)} true (2,0)).map
    (fun p => display (sourceOf p.val)) = some "@start(())" := by decide +kernel

example (cache : Bool) : ¬(recover changed small {(0,0)} cache (2,1)).isSome := by
  rw [recover_iff,← forced_iff,incomplete.1]
  decide

end SquareKit.FiniteTheory.Translation.Paths
