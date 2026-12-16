#!/usr/bin/env bash
# Supply the evidence directory from the contextual goals replay.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$(realpath "$1")
out=$(mktemp -d)
echo "Evidence in $out"
cp "$d"/{*.py,*.forms} "$out/"
for name in goals.py InspectGoal.lean relay.forms expected.forms;do
  cmp "$d/../contextual/$name" "$base/$name"
done
cmp scripts/forms.py "$base/forms.py"
for name in assist.py Suggest.lean Inspect.lean Choice.lean;do
  cmp "$d/../reuse/$name" "$base/$name"
done
cp "$base"/{*.olean,goals.py,forms.py,assist.py,Suggest.lean,Inspect.lean,relay.forms,expected.forms} "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  python3 -B test_batch.py
  python3 -B replay.py "$2"
' _ "$out" "$PWD"
