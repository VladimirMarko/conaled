#!/usr/bin/env bash
# Run from the repository root.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.WordSparseCases Applications.Resources.FirstOrderSharing \
  SquareKit.FirstOrderRestriction Applications.Stack.Uniform >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
cp "$d/../family/Family.lean" "$d/../law/Repeated.lean" \
  "$d/../sharing"/{Emit,Price,Bounds,Controls}.lean "$d/../addition/Binary.lean" "$d/Probe.lean" "$d/Refresh.lean" "$d/Sparse.lean" "$out/"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Family Repeated Emit Price Bounds Controls Binary Probe Refresh Sparse; do
  lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
    { tail -15 "$m.log"; exit 1; }
done
echo '=== Original lookup ==='
cat Probe.log
echo '=== Forward repair ==='
cat Refresh.log
echo '=== Sparse propagation ==='
cat Sparse.log
RUN
