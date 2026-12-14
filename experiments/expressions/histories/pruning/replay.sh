#!/usr/bin/env bash
# Run from the project root. Reuse the existing standalone comparison.
set -euo pipefail
d=experiments/expressions/histories
lake build Applications.Stack.Retain
log=$(mktemp)
trap 'rm -f "$log"' EXIT
bash "$d/blocks/replay.sh" | tee "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -d "$out"
cp "$d/pruning/"*.lean "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Mask Backward Filtered PruneSize Families Early Correlated PruneChecks; do
    lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
  done
' _ "$out"
