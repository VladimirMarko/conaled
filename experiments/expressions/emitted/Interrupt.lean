import Limits

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks
open CounterZip

def trial (s : Place) (n : Nat) :=
  Pulls.run (sticky (generate 2 3 none).step) (some (pack (project s))) n

theorem trial_eq (s : Place) (n : Nat) :
    trial s n = Prod.map id (some ∘ pack ∘ project) (Pulls.run (program 2 3) s n) := by
  rw [trial, runs (infinite 2 3), simulate]
  rfl

theorem six_cut : trial start 6 = ([(0,0)],some (pack (project paused))) := by
  rw [trial_eq,six]
  rfl

theorem seven_cut : trial paused 1 = ([(2,3)],some (pack (project (afterPair 2 3 1)))) := by
  rw [trial_eq,seven]
  rfl

theorem lost : (trial {paused with held := none} 3).1 ≠ (trial paused 3).1 := by
  rw [trial_eq, trial_eq, dropped]
  change [(4,3)] ≠ [(2,3)]
  decide

theorem extra :
    trial rewind 2 = trial paused 1 ∧ (trial rewind 1).1 ≠ (trial paused 1).1 := by
  simp only [trial_eq, reread, seven]
  exact ⟨True.intro, by change [] ≠ [(2,3)]; decide⟩

open Progress.Sequence Ordinary

def summaryTerm : Pipeline Inlet Nat :=
  Pipeline.send (fun z => z.2 - z.1) (.leaf .pairs)

theorem differences :
    interpret (attach (asSource 2 3)) summaryTerm =
      interpret (attach (output 2 3)) summaryTerm :=
  swap_code 2 3 summaryTerm

theorem logged (p q : Nat) (ns : List Nat) :
    erase (ns.foldl (fun r n => drive (generate p q none).tick n r)
      ({}, some (generate p q none).beginAt)) =
      Prod.map id (Option.map decodeCursor)
        (erase (ns.foldl (fun r n => drive ((programBody p q).emit []) n r)
          ({}, some (StackMachine.run denote startCode ((),())).1))) := by
  rw [drive_history, drive_history, init_eq, Ordinary.started]
  exact replay_both p q start ns

end StreamBlocks
