#!/usr/bin/env bash
# Start at the repository root. Reuse the previous optimizer and controls.
set -euo pipefail
d=experiments/expressions/histories
log=$(mktemp)
trap 'rm -f "$log"' EXIT
bash "$d/pruning/replay.sh" | tee "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -d "$out"
cp "$d/correlation/"*.lean "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Facts GuardCost Charge Correlation Scale SlotComparison Timing GuardCases; do
    lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
  done
  lean -EhasSorry -j1 --run Timing.lean
' _ "$out"
