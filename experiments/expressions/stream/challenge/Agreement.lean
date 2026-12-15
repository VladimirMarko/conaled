import Invisible
import PulseChecks
import AuthorFile_Pulse

namespace PulseReference
open PrefixTrial Projects.P_PulsePolicy

theorem correctOrdinary :
    decideWord Pulse.choose Pulse.move Pulse.start = intended := by
  refine agreement _ _ _ (fun i n => i.val = n) rfl ?_ ?_
  · rintro i _ rfl b
    cases b <;> rfl
  · rintro i _ rfl
    rfl

theorem correctProject : decideWord user_choose user_move user_start = intended := by
  refine agreement _ _ _ Eq rfl ?_ ?_
  · rintro m _ rfl b
    cases b <;> rfl
  · rintro m _ rfl
    rfl

theorem ordinary (r : Request) : Pulse.entry.execute r = run r := by
  change Pulse.run r = _
  rw [Pulse.law, Pulse.expected, correctOrdinary]
  rfl

theorem project (r : Request) : Projects.P_Pulse.entry_pulse.execute r = run r := by
  have h := Projects.P_Pulse.entry_pulse.correct r
  change Projects.P_Pulse.entry_pulse.execute r =
    fromStart (decideWord user_choose user_move user_start) r at h
  rw [correctProject] at h
  exact h

end PulseReference
