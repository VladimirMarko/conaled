import Recut
import Sensor

open Joint Frontier Repair Lean
namespace Sensor

theorem start : verify (get baseLeft) (get baseRight) inputs approved QbaseLeft.keys = true := by
  decide +kernel

theorem add : Certificate (get relayLeft) (get relayRight) inputs approved (· ∈ QrelayLeft.keys) :=
  checked (dirty := [envKey,key]) (table start) (by decide +kernel)

theorem remove : Certificate (get baseLeft) (get baseRight) inputs approved (· ∈ QbaseLeft.keys) :=
  checked (dirty := [envKey]) add (by decide +kernel)

theorem miss : recheck (get relayLeft) (get relayRight) (get switchLeft) (get switchRight)
    inputs approved QrelayLeft.keys QswitchLeft.keys [key] = false := by decide +kernel

theorem both : Certificate (get switchLeft) (get switchRight) inputs approved (· ∈ QswitchLeft.keys) :=
  checked (dirty := [key,envKey]) add (by decide +kernel)

theorem lost : ¬ Reach (get baseLeft) inputs approved key := by
  intro h
  obtain ⟨_,_,x,_⟩ := remove.sound _ h
  change none = some _ at x
  cases x

theorem gain : Reach (get relayLeft) inputs approved key := by
  have start : Reach (get relayLeft) inputs approved `Projects.P_Alarm.user_run :=
    .root (by decide +kernel)
  have env : Reach (get relayLeft) inputs approved envKey :=
    .step (c := QrelayLeft.Projects.P_Alarm.user_run)
      (es := QrelayLeft.children.Projects.P_Alarm.user_run) start rfl rfl
      (by decide +kernel) (by decide +kernel)
  exact .step (c := QrelayLeft.Projects.P_Alarm.user_env)
    (es := QrelayLeft.children.Projects.P_Alarm.user_env) env rfl rfl
    (by decide +kernel) (by decide +kernel)

end Sensor
