#!/usr/bin/env bash
# Use the completed auxiliary replay as input. Run in the repository root.
set -euo pipefail
ulimit -c 0
d=$(realpath "$(dirname "$0")")
f=$(realpath "$1")
out=$(mktemp -d)
echo "Origin in $out"
mkdir "$out/support"
cp "$d"/{Appearance,Selected,ControlsOrigin}.lean "$out/support/"
cp "$d/../reuse/Choice.lean" "$d/../choices/Path.lean" "$out/support/"
for mode in inline manual two options;do
  path="$out/$mode"
  mkdir "$path"
  prev=inline
  if [[ $mode == manual ]];then prev=manual;fi
  cp "$f/$prev/"{Project,Selection,Run}.lean "$f/$prev/source.forms" "$path/"
  cp "$d"/{Replay,Joined,OneCall,Earlier,Together,Twice}.lean "$path/"
  if [[ $mode == two ]];then
    python3 - "$path/source.forms" <<'PY'
from pathlib import Path
import sys
src = Path(sys.argv[1])
lines = src.read_text().splitlines()
i, = [i for i, line in enumerate(lines) if line.startswith("(def certified ")]
arg = lines[i][lines[i].index("(certify "):-1]
t = "(WithProof H Natural)"
lines[i:i+1] = [f"(def left ((a {t}) (b {t})) {t} a)",
                f"(def certified () {t} (left {arg} {arg}))"]
src.write_text("\n".join(lines) + "\n")
PY
    python3 scripts/forms.py emit "$path/source.forms" >"$path/Project.lean"
    sed -i 's/"x"/"fxx"/;s/:= \[.arg\]/:= [.fn,.arg,.arg]/;s/expectExpanded := true/expectExpanded := false/' "$path/Selection.lean"
  fi
  (cd "$path";split -a1 -b4600 source.forms source.;touch source.c;cat source.{a,b,c} | cmp - source.forms)
done
lake env bash -eu -s "$out" "$d" "$f" <<'RUN'
out=$1
d=$2
base="$out/support:$3/support:$LEAN_PATH"
compile() {
  for m in "$@";do
    command time -f '%e %M' -o "$m.cost" lean -j1 -EhasSorry -o "$m.olean" "./$m.lean" >"$m.log" 2>&1 ||
      { head -12 "$m.log" |cut -c1-150; exit 1; }
  done
}
command time -f '%e %M' -o "$out/association.cost" python3 "$d/associate.py" "$out"
(cd "$out/support";export LEAN_PATH="$base";compile Choice Path Selected Appearance ControlsOrigin)
for mode in inline manual two options;do (
  cd "$out/$mode"
  export LEAN_PATH="$PWD:$base" APPROVED_MODULE="$PWD/Project.olean"
  cmp expected.bin Project.olean
  compile Selection Run Replay Joined
  if [[ $mode == two ]];then compile Twice;else compile OneCall;fi
  if [[ $mode == manual ]];then compile Earlier;else compile Together;fi
  cmp expected.bin Project.olean
  cat Replay.log Joined.log
);done
cmp "$out/inline/records" "$out/manual/records"
cmp "$out/inline/Project.olean" "$out/options/Project.olean"
cd "$out/inline"
if APPROVED_MODULE="$PWD/Project.olean" LEAN_PATH="$out/manual:$PWD:$base" lean -j1 ./Joined.lean >shadow.log 2>&1;then exit 1;fi
grep -q 'shadowed Project' shadow.log
mkdir "$out/transplant"
cp ../manual/{Project,Selection,Run}.olean Replay.olean Joined.lean "$out/transplant/"
if cmp -s expected.bin "$out/transplant/Project.olean";then exit 1;fi
(
  cd "$out/transplant"
  export APPROVED_MODULE="$PWD/Project.olean" LEAN_PATH="$PWD:$base"
  compile Joined
  cmp ../manual/expected.bin Project.olean
  cp Joined.log ../inline/swapped.log
)
grep -Fq 'AuthorText.user_certified._proof_1 line some (128)' swapped.log
RUN
