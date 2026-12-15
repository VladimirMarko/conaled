#!/usr/bin/env bash
# Run from the repository root.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.WordRefreshCases Applications.Resources.FirstOrderSharing \
  SquareKit.FirstOrderRestriction Applications.Stack.Uniform >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
cp "$d/../family/Family.lean" "$d/../law/Repeated.lean" \
  "$d/../sharing"/{Emit,Price,Bounds,Controls}.lean "$d/../addition/Binary.lean" "$d/Probe.lean" "$d/Refresh.lean" "$out/"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Family Repeated Emit Price Bounds Controls Binary Probe Refresh; do
  lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
    { tail -15 "$m.log"; exit 1; }
done
cat Probe.log Refresh.log
RUN
