import Fit
import Trim
import Recut
import baseLeft
import baseRight
import relayLeft
import relayRight
import switchLeft
import switchRight

open Joint Frontier Repair Lean
namespace Sensor

def inputs := [`Projects.P_Alarm.user_run,`Projects.P_Alarm.user_expected,`Projects.P_Alarm.user_correct]
def library := [`ProjectReadings.Detail,`ProjectReadings.Alarm,`VariantCheck.report,
  `ProjectReadings.detailed,`SquareKit.Author.Truth,`ProjectReadings.Meets,`VariantCheck.swap_agrees,
  `Unit,`ProjectReadings.program]
def approved := `VariantCheck.swap :: library

theorem inserted : verify (get relayLeft) (get relayRight) inputs approved QrelayLeft.keys = true := by
  decide +kernel

theorem too_short : verify (get switchLeft) (get switchRight) inputs library QswitchLeft.keys = false := by
  decide +kernel

theorem whole : verify (get switchLeft) (get switchRight) inputs approved QswitchLeft.keys = true := by
  decide +kernel

theorem stale : verify (get relayLeft) (get switchRight) inputs approved QrelayLeft.keys = false := by
  decide +kernel

end Sensor

namespace Sensor

abbrev key := `Projects.P_Alarm.user_relay
noncomputable abbrev row := QswitchLeft.Projects.P_Alarm.user_relay

abbrev envKey := `Projects.P_Alarm.user_env
noncomputable abbrev envRow := QswitchLeft.Projects.P_Alarm.user_env

private def height : Option ConstantInfo → Nat
  | some (.defnInfo d) => match d.hints with
    | .regular n => n.toNat
    | _ => 0
  | _ => 0

theorem omitted : put key row relayLeft ≠ switchLeft := by
  intro h
  have absurd : 2 = (13 : Nat) := congrArg (fun t => height (get t envKey)) h
  contradiction

theorem current : ∀ n, Reach (get switchLeft) inputs approved n →
    Same (get switchLeft) (get switchRight) n := by
  have first := (table inserted).write (k := key) (a := row)
      (es := QswitchLeft.children.Projects.P_Alarm.user_relay) rfl (by
        intro m h f
        have safe : QswitchLeft.children.Projects.P_Alarm.user_relay.all
            (fun n => decide (n ∈ QrelayLeft.keys ∨ n ∈ approved)) = true := by decide +kernel
        have seen := (of_decide_eq_true (List.all_eq_true.mp safe m h)).resolve_right f
        exact Or.inr seen)
  have once := realized (u := put key row relayLeft) (v := put key row relayRight) first rfl rfl rfl rfl
  have second := once.write (k := envKey) (a := envRow)
      (es := QswitchLeft.children.Projects.P_Alarm.user_env) rfl (by
        intro m h f
        have safe : QswitchLeft.children.Projects.P_Alarm.user_env.all
            (fun n => decide (n ∈ QrelayLeft.keys ∨ n ∈ approved)) = true := by decide +kernel
        have seen := (of_decide_eq_true (List.all_eq_true.mp safe m h)).resolve_right f
        exact Or.inr (Or.inr seen))
  exact (realized (u := switchLeft) (v := switchRight) second rfl rfl rfl rfl).sound

end Sensor
