import Removal
import Projection

open Joint Repair Frontier Lean
namespace Sensor

/-- Two layouts with the same in-order occurrences and different visible definitions. -/
def duplicate (a b : ConstantInfo) : Index := .branch .leaf envKey a (.branch .leaf envKey b .leaf)
def rotate (a b : ConstantInfo) : Index := .branch (.branch .leaf envKey a .leaf) envKey b .leaf

theorem shadow (a b : ConstantInfo) (bad : a ≠ b) :
    get (duplicate a b) envKey ≠ get (rotate a b) envKey := by
  change some a ≠ some b
  exact fun h => bad (Option.some.inj h)

theorem clash : QrelayLeft.Projects.P_Alarm.user_env ≠ envRow := by
  intro h
  have diff : 2 = (13 : Nat) := congrArg (fun c => match c with
    | ConstantInfo.defnInfo d => match d.hints with
      | .regular i => i.toNat
      | _ => 0
    | _ => 0) h
  contradiction

def hide (n : Name) : ConstantInfo → ConstantInfo
  | .defnInfo d => .defnInfo {d with value := .mdata {} (.mdata {} (.const n []))}
  | c => c

theorem invisible (n : Name) : children (hide n row) = children (hide key row) := by rfl

theorem refuse_raw (n : Name) : edges key (hide n row) = none := by rfl

theorem see (n : Name) : edges key (project (hide n row)) =
    some [`ProjectReadings.Detail,`ProjectReadings.Detail,key,n] := by rfl

theorem change_visible : project (hide key row) ≠ project (hide envKey row) := by
  intro h
  have x := congrArg (edges key) h
  rw [see,see] at x
  exact (by decide +kernel : some [`ProjectReadings.Detail,`ProjectReadings.Detail,key,key] ≠
    some [`ProjectReadings.Detail,`ProjectReadings.Detail,key,envKey]) x

end Sensor
