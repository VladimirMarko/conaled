#!/usr/bin/env bash
# Give the output directory of the contextual replay.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$(realpath "$1")
out=$(mktemp -d)
echo "Evidence in $out"
for name in goals.py InspectGoal.lean;do cmp "$d/../contextual/$name" "$base/$name";done
cmp scripts/forms.py "$base/forms.py"
for name in assist.py Suggest.lean Inspect.lean Choice.lean;do
  cmp "$d/../reuse/$name" "$base/$name"
done
cp "$base"/{*.olean,goals.py,forms.py,assist.py,Suggest.lean,Inspect.lean} "$out/"
cp "$d"/{*.lean,*.py,*.forms} "$d"/../discovery/{lookup.py,TestChoice.forms,FindApps.lean} \
  "$d/../enclosure.forms" "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for name in FindApps Chains;do
    lean -j1 -EhasSorry -o "$name.olean" "$name.lean"
  done
  python3 -B test_chain.py
' _ "$out"
python3 -B scripts/forms.py check "$out/Installed.forms"
