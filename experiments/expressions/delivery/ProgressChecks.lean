import AuthorFile_Generate
import AuthorFile_Grow
import Ordinary
import Compare

set_option autoImplicit false
set_option warningAsError true

namespace Delivered
open Feedback Projects SquareKit.GuardedStreamCompiler
open SquareKit.GuardedStreamCompiler.Execution

theorem initial (n : Nat) :
    P_Generate.entry_generate.execute n = (List.range n).map PairCheck.answer ∧
    Fresh.entry.execute n = (List.range n).map PairCheck.answer :=
  ⟨P_Generate.entry_generate.correct n, Fresh.entry.correct n⟩

theorem changed (n : Nat) :
    P_Grow.entry_grow.execute n = (List.range n).map GrowthCheck.requested ∧
    FasterGrowth.entry.execute n = (List.range n).map GrowthCheck.requested :=
  ⟨(P_Grow.entry_grow.correct n).trans (congrArg (fun f => (List.range n).map f)
      (funext GrowthCheck.project_formula)),
    (FasterGrowth.entry.correct n).trans (congrArg (fun f => (List.range n).map f)
      (funext GrowthCheck.formula))⟩

def machine := (operations P_Growth.user_State).step P_Rapid.user_body P_Growth.user_start

theorem compiled_growth :
    compile (operations P_Growth.user_State).target P_Rapid.user_body =
      denote (semantics _) P_Rapid.user_body :=
  compiled _ (realizes _) _

theorem productive (n : Nat) :
    Progress.Delivers (Progress.guarded machine) [] (P_Grow.entry_grow.execute n)
      (Progress.advance machine [] n) n :=
  (operations _).delivery _ _ _ n

theorem requests (n m : Nat) :
    request P_Rapid.user_body P_Growth.user_start n (P_Grow.entry_grow.execute m) =
      (P_Grow.entry_grow.execute n, P_Grow.entry_grow.execute (max m n)) := by
  rw [(changed m).1, (changed n).1, (changed (max m n)).1]
  exact request_exact _ P_Rapid.user_checked _ _ CheckedFeedback.second.1 n m

theorem rejected : ¬ Progress.Productive (Progress.filterProducer (fun _ => false) machine) [] :=
  Progress.filter_no_match _ _ (fun _ => rfl) _

theorem exhausted : Progress.search (Progress.guarded machine) 0 [] = none ∧
    Progress.search (Progress.guarded machine) 1 [] = some (((0,0), [(0,0)]), 1) := ⟨rfl, rfl⟩

end Delivered

namespace Delivered
open Feedback Projects SquareKit.GuardedStreamCompiler
open SquareKit.GuardedStreamCompiler.Execution

theorem resume_growth (xs : List (Nat × Nat)) (n : Nat) (h : Agrees xs GrowthCheck.requested) :
    let ys := Progress.advance machine xs n
    Progress.Delivers (Progress.guarded machine) xs
      ((List.range n).map fun i => GrowthCheck.requested (xs.length + i)) ys n ∧
    Agrees ys GrowthCheck.requested ∧ ys.length = xs.length + n := by
  have fixed := solves P_Rapid.user_body P_Rapid.user_checked P_Growth.user_start
  have law : GrowthCheck.requested = denote (semantics _) P_Rapid.user_body GrowthCheck.requested :=
    CheckedFeedback.second.1.symm.trans
      (fixed.trans (congrArg (denote (semantics _) P_Rapid.user_body) CheckedFeedback.second.1))
  exact resume _ (realizes _) _ P_Rapid.user_checked P_Growth.user_start _ law xs h n

def leak : Code (Nat × Nat) := .app P_Rapid.user_cross .recur

theorem leak_delivers (n : Nat) :
    let c := (operations _).step leak (0,0)
    Progress.Delivers (Progress.guarded c) [] (emit leak (0,0) n) (Progress.advance c [] n) n :=
  (operations _).delivery _ _ _ _

theorem leak_disagrees : emit leak (0,0) 2 ≠ P_Grow.entry_grow.execute 2 := by
  change [(1,1),(1,1)] ≠ [(0,0),(1,1)]
  decide

theorem silent_vacuous (v : Nat × Nat) (ys : List (Nat × Nat)) (k : Nat)
    (h : Progress.Evaluates (Progress.filterProducer (fun _ => false) machine)
      [] (v, ys) k) : v = GrowthCheck.requested 0 := by
  exact False.elim (Progress.silent_no_evaluation (fun xs => (machine xs).2) h)

end Delivered
