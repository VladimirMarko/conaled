#!/usr/bin/env bash
# Use the generated project and replay controls from the compact pass.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.DemandSupport >"$out/build.log" 2>&1 ||
  { tail -12 "$out/build.log"; exit 1; }
lake env lean -j1 -EhasSorry Examples/DemandSupport.lean
bash "$d/../compact/replay.sh" >"$out/compact.log" 2>&1 ||
  { tail -16 "$out/compact.log"; exit 1; }
base=$(sed -n 's/^Full project in //p' "$out/compact.log")
echo "Full project in $base"
cp "$d/Pruned.lean" "$base/project/"
lake env bash -eu -s "$base" <<'RUN'
cd "$1/project"
export LEAN_PATH="$PWD:$1/support:$LEAN_PATH"
lean -j1 -EhasSorry -o Pruned.olean Pruned.lean
RUN
