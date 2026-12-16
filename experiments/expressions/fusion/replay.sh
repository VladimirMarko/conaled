#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.SequencePrograms Applications.Progress.SequenceTotal \
  >"$out/build.log" 2>&1 || { tail -16 "$out/build.log"; exit 1; }
bash "$d/../held/replay.sh" >"$out/held.log" 2>&1 || { tail -15 "$out/held.log"; exit 1; }
held=$(sed -n '1s/^Evidence in //p' "$out/held.log")
test -f "$held/Schedule.olean"
cp "$d/InstalledPairs.lean" "$out/"
lake env bash -eu -c '
cd "$1"
export LEAN_PATH="$PWD:$2:$LEAN_PATH"
lean -j1 -EhasSorry -o InstalledPairs.olean InstalledPairs.lean' _ "$out" "$held"
