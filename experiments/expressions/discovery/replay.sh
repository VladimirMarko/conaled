#!/usr/bin/env bash
# Supply the evidence directory from the contextual goals replay.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$(realpath "$1")
out=$(mktemp -d)
echo "Evidence in $out"
cp "$d"/{*.lean,*.py,*.forms} "$out/"
cp "$d"/../enclosure.forms "$out/"
for name in goals.py InspectGoal.lean relay.forms;do
  cmp "$d/../contextual/$name" "$base/$name"
done
cmp scripts/forms.py "$base/forms.py"
for name in assist.py Suggest.lean Inspect.lean Choice.lean;do
  cmp "$d/../reuse/$name" "$base/$name"
done
cp "$base"/{*.olean,goals.py,forms.py,assist.py,Suggest.lean,Inspect.lean,relay.forms} "$out/"
lake build Examples.LexicalWork >"$out/lexical.log" 2>&1 ||
  { tail -15 "$out/lexical.log"; exit 1; }
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -j1 -EhasSorry -o FindApps.olean FindApps.lean
  lean -j1 -EhasSorry -o Inventory.olean Inventory.lean >signatures
  python3 -B provenance.py "$2"
  python3 -B lookup_test.py
  wc -c observations/*-*
' _ "$out" "$d/../lexical/lookup.py"
python3 -B scripts/forms.py check "$out/expected.forms"
