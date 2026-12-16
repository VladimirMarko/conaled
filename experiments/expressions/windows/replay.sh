#!/usr/bin/env bash
# Supply the completed delivery replay for the installed projects and ordinary comparison.
set -euo pipefail
base=$(realpath "$1")
test -s "$base/Costs.olean"
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Windows in $out"
cp "$d"/*.lean "$out/"
lake env bash -eu -s "$out" "$base" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$LEAN_PATH"
for m in Lags Plan InstalledPlans Limit Price Requests Checks Tariffs;do
  lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
    { head -20 "$m.log";exit 1; }
  cat "$m.log"
done
lean -j1 -EhasSorry --run Tariffs.lean >rows
RUN
python3 "$d/predict.py" <"$out/rows"
cat "$out/rows"
