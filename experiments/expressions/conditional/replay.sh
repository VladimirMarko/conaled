#!/usr/bin/env bash
# Pass the contextual replay directory.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$(realpath "$1")
out=$(mktemp -d)
echo "Evidence in $out"
for name in goals.py InspectGoal.lean;do
  cmp "$d/../contextual/$name" "$base/$name"
done
for name in assist.py Suggest.lean Inspect.lean Choice.lean;do
  cmp "$d/../reuse/$name" "$base/$name"
done
cmp scripts/forms.py "$base/forms.py"
cp "$d"/*.{py,forms,lean} "$d/../batch"/{batch.py,choose.forms,depends.forms} "$out/"
cp "$base"/{*.olean,goals.py,forms.py,assist.py,Suggest.lean,Inspect.lean} "$out/"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -EhasSorry -o PairCheck.olean PairCheck.lean
python3 -B test_probe.py
python3 -B test_reader.py
RUN
