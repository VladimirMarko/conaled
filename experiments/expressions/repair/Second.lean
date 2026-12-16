import Sensor
import twiceLeft
import twiceRight

open Joint Frontier Repair Lean
namespace Sensor

theorem before : verify (get twiceLeft) (get twiceRight) inputs approved QtwiceLeft.keys = true := by
  decide +kernel

theorem stale_relay : verify (get twiceLeft) (get switchRight) inputs approved QtwiceLeft.keys = false := by
  decide +kernel

theorem one : ∀ n, Reach (get switchLeft) inputs approved n →
    Same (get switchLeft) (get switchRight) n := by
  have first := (table before).write (k := key) (a := row)
      (es := QswitchLeft.children.Projects.P_Alarm.user_relay) rfl (by
        intro m h f
        have safe : QswitchLeft.children.Projects.P_Alarm.user_relay.all
            (fun n => decide (n ∈ QtwiceLeft.keys ∨ n ∈ approved)) = true := by decide +kernel
        exact Or.inr ((of_decide_eq_true (List.all_eq_true.mp safe m h)).resolve_right f))
  exact (realized (u := switchLeft) (v := switchRight) first rfl rfl rfl rfl).sound
end Sensor
