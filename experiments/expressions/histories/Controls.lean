import Recovery

/-! Negative controls distinguish a correlation from its two marginal lists. -/
namespace Histories
open SquareKit.Author AuthorText Branches

def correlated : P 0 :=
  .seq (.alt (.pure false) (.pure true))
    (.seq (.branch 0 (.pure true) (.emit true)) (.read 1))

def paired : Runs := [([],false),([true],true)]
def wrong : Runs := [([],true),([true],false)]

theorem binds_once : publicOnly (encode correlated Fin.elim0) = paired := by
  rw [run_public]
  decide +kernel

theorem wrong_association :
    paired.map Prod.fst = wrong.map Prod.fst ∧
    (paired.map Prod.snd).reverse = wrong.map Prod.snd ∧
    publicOnly (encode correlated Fin.elim0) ≠ wrong := by
  rw [binds_once]
  decide +kernel

example : raw (encode (.seq (.emit true) .fail : P 0) Fin.elim0) = [] := by
  rw [run_raw]
  decide +kernel

example : publicOnly (encode blocked Fin.elim0) = onePublic := by
  rw [run_public]
  decide +kernel

abbrev exampleTerm := user_demo Answer (user_cat Runs)

theorem demo_full : raw exampleTerm = [([false,true],false),([true],false)] := by
  decide +kernel

theorem demo_hidden : publicOnly exampleTerm = [([true],false),([true],false)] := by
  rw [← observation exampleTerm (user_member Answer id (user_cat Runs)), demo_full]
  decide +kernel

/-- A new stateful interpretation, evaluated from the recorded full list. -/
example : exampleTerm List.reverse (fun u => u ++ u) collect [true,false] [] =
    [([false,true,false,true],false), ([true,false,true,false],false)] := by
  rw [replay exampleTerm (user_member Answer id (user_cat Runs))
    List.reverse (fun u => u ++ u) collect [true,false] [], demo_full]
  decide +kernel

def forgetPrefix : Experiment := fun _ _ => user_reset Answer

theorem same_empty : raw forgetPrefix = raw (user_val Answer red) := rfl

theorem different_prefix : forgetPrefix ≠ user_val Answer red := by
  intro h
  have e := congrArg (fun p : Experiment => p id id collect [true] []) h
  exact (by decide +kernel : [([],false)] ≠ [([true],false)]) e

theorem reset_excluded : ¬ Generated forgetPrefix := by
  intro g
  have r : Generated (user_val Answer red) := fun _ h _ _ _ _ _ => h red
  exact different_prefix ((eq_iff _ _ g r).mpr same_empty)

end Histories
