#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Starter evidence in $out"
lake build Examples.BindingLibrary Examples.ProjectEntry Examples.ExpressionLibrary > "$out/build.log" 2>&1
cp "$d/"{Echo.forms,Echo.lean,Inventory.lean} "$out/"
bash "$d/prepare.sh" "$out"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Starter Echo;do lean -j1 -EhasSorry -o "$f.olean" "$f.lean"; done
lean --run Inventory.lean Echo Echo.entry >Echo.inventory
RUN
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
{ echo '(library (Examples ExpressionLibrary) (SquareKit Author transfer) unused)';cat "$out/Echo.forms"; } >"$out/Leak.forms"
for f in Echo Leak;do
  python3 scripts/forms-project.py emit "$out/$f.forms" "$out/$f"
  python3 scripts/forms-project.py run "$out/$f.forms" echo apple |grep -x apple
  cp "$out/$f/AuthorFile_$f.lean" "$out/"
done
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Echo Leak;do lean -j1 -EhasSorry -o "AuthorFile_$f.olean" "AuthorFile_$f.lean" > "$f.log";done
lean --run Inventory.lean AuthorFile_Echo Projects.P_Echo.entry_echo >Project.inventory
if lean --run Inventory.lean AuthorFile_Leak Projects.P_Leak.entry_echo >Leak.inventory 2>Leak.err;then exit 1;fi
grep -x 'outside starter: Examples.ExpressionLibrary' Leak.err
RUN
