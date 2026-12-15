#!/usr/bin/env bash
# Pass the evidence directories from both stream replays.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$(realpath "$1")
challenge=$(realpath "$2")
out=$(mktemp -d)
echo "Policy evidence in $out"
lake build Applications.Languages.Machines Examples.UnaryFailure Applications.Incremental.Future >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
cp "$d/"*.lean "$out/"
lake env bash -eu -s "$out" "$base" "$challenge" <<'RUN'
cd "$1"
export LEAN_PATH="$1:$2/base:$3:$LEAN_PATH"
for f in Orbit Monitor Residual Certificate PulseTest Expand Minimum Remember Context Costs;do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean"
done
RUN
