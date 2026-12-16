#!/usr/bin/env bash
# From the repository root in the project shell.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.WordChunks Applications.Incremental.WeightBuild >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
bash "$d/../compressed/replay.sh" >"$out/compressed.log" 2>&1 ||
  { tail -15 "$out/compressed.log"; exit 1; }
prior=$(sed -n '1s/^Evidence in //p' "$out/compressed.log")
test -s "$prior/Probe.olean"
cp "$d/Query.lean" "$out/"
lake env bash -eu -s "$out" "$prior" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$LEAN_PATH"
lean -j1 -EhasSorry -o Query.olean Query.lean >rows 2>&1 ||
  { tail -15 rows; exit 1; }
cat rows
RUN
