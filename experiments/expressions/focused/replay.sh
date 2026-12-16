#!/usr/bin/env bash
set -euo pipefail
src=$(realpath "$(dirname "$0")")
work=$(mktemp -d)
echo "Evidence in $work"
cp scripts/{forms.py,forms-project.py} "$src"/*.py "$src/Elim.forms" "$work/"
cp "$src/../conditional/failed.forms" "$work/Relay.forms"
cp "$src/../fresh/kit/Starter.lean" "$work/"
lake env bash -eu -s "$work" "$src" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -EhasSorry -o Starter.olean Starter.lean
python3 -B test_focus.py
python3 -B feedback.py failure >transcript
if python3 -B focus.py read failure >summary;then exit 1;else test "$?" = 1;fi
python3 -B focus.py signature failure ind >ind.type
wc -c transcript summary ind.type
cmp Fixed.forms "$2/../conditional/expected.forms"
for name in Full Focus;do
  cp "$2/$name.forms" .
  python3 -B contract.py Elim.forms "$name.forms"
done
if python3 -B contract.py Elim.forms Elim.forms;then exit 1;fi
for name in Full Focus Fixed Other Right Renamed;do
  python3 -B forms-project.py check "$name.forms" >"$name.log"
  python3 -B forms-project.py emit "$name.forms" "$name-input"
  unit=AuthorFile_$name
  cp "$name-input/$unit.lean" .
  lean -j1 -EhasSorry -o "$unit.olean" "$unit.lean" >"$name.emitted"
done
RUN
