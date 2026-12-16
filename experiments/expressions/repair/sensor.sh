#!/usr/bin/env bash
# Run after words.sh. Reuse the compiled logical interface only.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
o=$(realpath "$1")
f=$(realpath "$2")
old=$(realpath "$3")
cross=$(realpath "$4")
words=$(realpath "$5")
work=$(mktemp -d)
echo "Sensor in $work"
ulimit -c 0
cp "$d"/{ReadAlarm,Sensor,Recut,Second,Removal,BoundaryCases}.lean "$work/"
cp "$d/../joint/Count.lean" "$work/"
cp "$d/../scope/Alarm.expected" "$work/"
for mode in base relay switch twice;do
  mkdir "$work/$mode"
  src="$work/$mode/Alarm.forms"
  cp "$d/../scope/Alarm.forms" "$src"
  if [[ $mode != base ]];then
    sed -i '/^(use Truth)/i (library (Examples VariantCheck) (VariantCheck swap) swap)' "$src"
    sed -i '/^(def env/i (def relay ((i Detail)) Detail i)' "$src"
    sed -i '/^(def env/s/Detail i)/Detail (relay i))/' "$src"
  fi
  if [[ $mode == switch ]];then sed -i '/^(def relay/s/Detail i)/Detail (swap i))/' "$src";fi
  if [[ $mode == twice ]];then sed -i '/^(def relay/s/Detail i)/Detail (swap (swap i)))/' "$src";fi
  for side in Left Right;do
    t="$work/$mode/$side"
    mkdir "$t"
    command time -f "%e %M" -o "$t/emit.cost" python3 scripts/forms-project.py emit "$src" "$t/source"
    cp "$t/source/AuthorFile_Alarm.lean" "$t/"
  done
  cmp "$work/$mode/"{Left,Right}/AuthorFile_Alarm.lean
done
lake env bash -eu -s "$work" "$old" "$cross" "$words" "$o" "$f" <<'RUN'
cd "$1"
lib="$1:$4:$3:$2/proof:$6/support:$5/ref:$LEAN_PATH"
compile() {
  for m in "$@";do
    command time -f '%e %M' -o "$m.cost" timeout 100s lean -j1 -M6144 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { head -15 "$m.log"|cut -c1-170;exit 1; }
  done
}
export LEAN_PATH="$lib"
compile ReadAlarm Count
for mode in base relay switch twice;do
  expected="0,1,2,3"
  if [[ $mode == switch ]];then expected="1,0,2,3";fi
  for side in Left Right;do
    t="$1/$mode/$side"
    label="$mode$side"
    export LEAN_PATH="$t:$lib"
    export SENSOR_OLEAN="$t/AuthorFile_Alarm.olean"
    (cd "$t";compile AuthorFile_Alarm)
    cat >"$label.lean" <<LEAN
import ReadAlarm
#readAlarm Q$label
#indexJoint Q$label $label
LEAN
    compile "$label"
    cat >"$t/Fields.lean" <<LEAN
import AuthorFile_Alarm
import Count
import $label
#probeEntry "../../Alarm.expected"
open Projects.P_Alarm
theorem overlap :
    Selected.Projects.P_Alarm.user_run = Q$label.Projects.P_Alarm.user_run ∧
    Selected.Projects.P_Alarm.user_expected = Q$label.Projects.P_Alarm.user_expected ∧
    Selected.Projects.P_Alarm.user_correct = Q$label.Projects.P_Alarm.user_correct := ⟨rfl,rfl,rfl⟩
LEAN
    cat >"$t/Direct.lean" <<LEAN
import AuthorFile_Alarm
open Projects.P_Alarm

theorem contract (i : Fin 4) : entry_sensor.execute i = ProjectReadings.coarse (user_env i) :=
  entry_sensor.correct i

theorem details : [0,1,2,3].map (fun i => user_env i ()) = [$expected] := by decide +kernel

theorem result : [0,1,2,3].map entry_sensor.execute = [0,0,0,1] := by decide +kernel
LEAN
    (cd "$t";compile Fields Direct)
  done
done
export LEAN_PATH="$1/base/Left:$lib"
if lean -j1 twiceRight.lean >shadow.log 2>&1;then exit 1;fi
grep -q 'shadowed sensor' shadow.log
export LEAN_PATH="$lib"
compile Sensor Second Removal BoundaryCases
# Give competing checks the same imports and fixed policy.
sed '/^theorem inserted/,$d' Sensor.lean >Policy.lean
echo 'end Sensor' >>Policy.lean
for name in AllRows OldRows CompareTrees FindRows PatchRows;do
  cat >"$name.lean" <<'LEAN'
import Policy
open Joint Frontier Repair Sensor
LEAN
done
cat >>AllRows.lean <<'LEAN'
theorem rebuild : verify (get switchLeft) (get switchRight) inputs approved QswitchLeft.keys = true := by
  decide +kernel
LEAN
cat >>OldRows.lean <<'LEAN'
theorem prior : verify (get relayLeft) (get relayRight) inputs approved QrelayLeft.keys = true := by
  decide +kernel
LEAN
cat >>CompareTrees.lean <<'LEAN'
theorem compare_trees : switchLeft = switchRight := rfl
LEAN
cat >>FindRows.lean <<'LEAN'
theorem find_rows :
    QrelayLeft.keys = QswitchLeft.keys ∧ QrelayRight.keys = QswitchRight.keys ∧
    QrelayLeft.keys.filter (fun n => !matchesRow (get relayLeft) (get switchLeft) n) =
      [`Projects.P_Alarm.user_env, `Projects.P_Alarm.user_relay] ∧
    QrelayRight.keys.filter (fun n => !matchesRow (get relayRight) (get switchRight) n) =
      [`Projects.P_Alarm.user_env, `Projects.P_Alarm.user_relay] := by decide +kernel
LEAN
sed -i '1i import OldRows' PatchRows.lean
cat >>PatchRows.lean <<'LEAN'
theorem patch_rows : Certificate (get switchLeft) (get switchRight) inputs approved (· ∈ QswitchLeft.keys) :=
  checked (dirty := [`Projects.P_Alarm.user_env, `Projects.P_Alarm.user_relay]) (table prior) (by decide +kernel)
LEAN
compile Policy AllRows OldRows CompareTrees FindRows PatchRows
RUN
