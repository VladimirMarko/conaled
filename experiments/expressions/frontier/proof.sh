#!/usr/bin/env bash
# A second valid proof of the same type changes the ordered source references.
set -euo pipefail
o=$(realpath "${1:?pass the materialize replay directory}")
r=$(realpath "${2:?pass the supplier replay directory}")
mkdir "$r/proof"
sed '/^  (bitcases /s/(same Word x)/(chain Word x x x (same Word x) (same Word x))/' \
  "$r/same/input.forms" >"$r/proof/choice.forms"
python3 scripts/forms.py emit "$r/proof/choice.forms" >"$r/proof/Project.lean"
cp "$r/same/"{Live.lean,evidence.forms} "$r/proof/"
sed 's/= none :=/= some "reads" :=/' "$r/same/Validation.lean" >"$r/proof/Crossed.lean"
lake env bash -eu -s "$o" "$r" <<'RUN'
o=$1;r=$2
cd "$r/proof"
# Resolve dependencies through the unchanged library and the independent
# reference. Do not borrow the installed Project or Live from the first run.
export LEAN_PATH="$PWD:$r/ref:$r/support:$o/ref:$LEAN_PATH"
for m in Project Live Crossed;do
  lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
    { tail -12 "$m.log";exit 1; }
done
RUN
