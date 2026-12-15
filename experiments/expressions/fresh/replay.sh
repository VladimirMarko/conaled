#!/usr/bin/env bash
# Run from the repository root with the starter modules built.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
stage=${1:-initial}
echo "$stage evidence in $out"
cp -r "$d/entries" "$out/"
cp scripts/InspectEntry.lean "$out/"
cp "$d/Held.lean" "$d/probes.md" "$out/"
cp "$d/initial/"* "$out/"
cp "$d/kit/"{Starter,Inventory}.lean "$out/"
case "$stage" in
  initial) ;;
  change) cp "$d/change/"* "$out/" ;;
  *) exit 2 ;;
esac
bash "$d/kit/prepare.sh" "$out"
cmp "$d/kit/Starter.lean" "$out/Starter.lean"
lake env bash -eu -s "$out" "$stage" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
modules=(Starter Peel Checks Request)
if [[ $2 == change ]];then modules+=(Split Change Direct CutChecks);fi
modules+=(Alternative Controls Bridge)
if [[ $2 == change ]];then modules+=(CutControls CutOpen);fi
for m in "${modules[@]}";do
  time lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" || { tail -10 "$m.log";exit 1; }
done
RUN
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for f in Peel Alt;do
  python3 scripts/forms-project.py emit "$out/$f.forms" "$out/$f-translation"
  cp "$out/$f-translation/"*.lean "$out/"
done
lake env bash -eu -s "$out" "$stage" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
modules=(AuthorFile_Elim AuthorFile_Peel Installed Agreement AuthorFile_Alt Held)
if [[ $2 == change ]];then modules+=(Cut Result OpenProbe);fi
for m in "${modules[@]}";do
  time lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" || { tail -10 "$m.log";exit 1; }
done
targets=('Peel Peel.entry' 'Alternative Alternative.entry' 'AuthorFile_Peel Projects.P_Peel.entry_go AuthorFile_Elim' 'AuthorFile_Alt Projects.P_Alt.entry_peel Alternative')
if [[ $2 == change ]];then
  targets+=('Peel Peel.cutEntry' 'Alternative Alternative.cutEntry' 'AuthorFile_Peel Projects.P_Peel.entry_slice AuthorFile_Elim' 'AuthorFile_Alt Projects.P_Alt.entry_cut Alternative')
fi
for pair in "${targets[@]}";do
  read -ra fields <<<"$pair"
  lean -j1 --run InspectEntry.lean "entries/${fields[1]}" "${fields[0]}" "${fields[1]}"
  if [[ $2 == change && ( ${fields[0]} == Alternative || ${fields[0]} == AuthorFile_Alt ) ]];then fields+=(Split);fi
  lean -j1 --run Inventory.lean "${fields[@]}" >"${fields[1]}.inventory"
  grep -c '^uses ' "${fields[1]}.inventory"
done
lean -j1 -EhasSorry --run Observe.lean probes.md
if [[ $2 == change ]];then
  for m in CutRunner RunCut;do
    lean -j1 --run "$m.lean" 01 10 |grep -x 00101
  done
fi
for m in Runner Run;do
  lean -j1 --run "$m.lean" 011 0 |grep -x 101011
done
RUN
python3 scripts/forms-project.py run "$out/Peel.forms" go 011 0 |grep -x 101011
python3 scripts/forms-project.py run "$out/Alt.forms" peel 011 0 |grep -x 101011
if [[ $stage == change ]];then
  python3 scripts/forms-project.py run "$out/Peel.forms" slice 01 10 |grep -x 00101
  python3 scripts/forms-project.py run "$out/Alt.forms" cut 01 10 |grep -x 00101
fi
bash "$d/reject.sh" "$stage" "$out"
