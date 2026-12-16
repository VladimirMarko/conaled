#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.StreamBlocks >"$out/build.log" 2>&1 || { tail -20 "$out/build.log"; exit 1; }
bash "$d/../fusion/replay.sh" >"$out/fusion.log" 2>&1 || { tail -20 "$out/fusion.log"; exit 1; }
fusion=$(sed -n '1s/^Evidence in //p' "$out/fusion.log")
held=$(sed -n '1s/^Evidence in //p' "$fusion/held.log")
test -f "$fusion/InstalledPairs.olean"
test -f "$held/Schedule.olean"
cp "$d"/*.lean "$out/"
lake env bash -eu -c '
cd "$1"
export LEAN_PATH="$PWD:$2:$3:$LEAN_PATH"
for f in Scalar Target Budgets Ordinary Replace Traces Selected Boundary Compare Run Accounting Limits Interrupt;do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean" >"$f.log" 2>&1 || { tail -20 "$f.log";exit 1; }
done
lean -j1 -EhasSorry --run Run.lean >rows
' _ "$out" "$fusion" "$held"
python3 "$d/check.py" <"$out/rows"
