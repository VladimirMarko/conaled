#!/usr/bin/env bash
# Run from the project root. Reuse the existing standalone comparison.
set -euo pipefail
d=experiments/expressions/histories
lake build Applications.Stack.Retain
log=$(mktemp)
trap 'rm -f "$log"' EXIT
bash "$d/compiler/reuse.sh" | tee "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -d "$out"
cp "$d/blocks/"*.lean "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Loop Blocks LowerBlocks Stored Packed Demand ReuseOrder Compact Samples; do
    lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
  done
' _ "$out"
