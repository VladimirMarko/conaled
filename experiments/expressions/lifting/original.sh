#!/usr/bin/env bash
set -euo pipefail
kit=$(realpath "$(dirname "$0")")
f=experiments/expressions/fresh
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.BindingLibrary Examples.ProjectEntry >"$out/build.log" 2>&1
python3 "$kit/revise.py" "$out"
cp "$kit/"{Lifting,ArithmeticCheck}.lean "$f/kit/Starter.lean" "$out/"
lake env bash -eu -c '
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Starter Lifting ArithmeticCheck;do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean"
done' _ "$out"
for stage in initial change;do
 d="$out/$stage"
 cp "$f/initial/"{Installed,Checks}.lean scripts/InspectEntry.lean "$f/kit/Inventory.lean" "$d/"
 cp -r "$f/entries" "$d/"
 if [ "$stage" = change ];then cp "$f/change/"{Cut,CutChecks}.lean "$d/";fi
 LEAN_PATH="$out" python3 scripts/forms-project.py emit "$d/Peel.forms" "$d/gen"
 cp "$d/gen/"*.lean "$d/"
 lake env bash -eu -s "$d" "$stage" "$out" <<'RUN'
cd "$1"
stage=$2
export LEAN_PATH="$PWD:$3:$LEAN_PATH"
mods=(Peel AuthorFile_Elim AuthorFile_Peel Checks Installed)
if [ "$stage" = change ];then mods+=(CutChecks Cut);fi
for m in "${mods[@]}";do
  lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { tail -14 "$m.log";exit 1; }
done
targets=('Peel Peel.entry' 'AuthorFile_Peel Projects.P_Peel.entry_go AuthorFile_Elim')
if [ "$stage" = change ];then targets+=('Peel Peel.cutEntry' 'AuthorFile_Peel Projects.P_Peel.entry_slice AuthorFile_Elim');fi
for e in "${targets[@]}";do
 read -ra pair <<<"$e"
 lean --run InspectEntry.lean "entries/${pair[1]}" "${pair[0]}" "${pair[1]}"
 lean --run Inventory.lean "${pair[@]}" Lifting >"${pair[1]}.inventory"
done
RUN
done
