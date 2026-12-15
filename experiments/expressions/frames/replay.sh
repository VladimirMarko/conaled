#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Applications.Stack.PrimitiveCalls >"$out/build.log" 2>&1 ||
  { tail -16 "$out/build.log"; exit 1; }
bash "$here/../capability/replay.sh" >"$out/full.log" 2>&1 ||
  { tail -12 "$out/full.log"; exit 1; }
base=$(sed -n '1s/^Evidence in //p' "$out/full.log")
echo "Full project in $base"
cp "$here"/{Codec,Framing,Final,Limits,Price,Cases}.lean "$base/project/"
lake env bash -eu -s "$base" <<'RUN'
cd "$1/project"
export LEAN_PATH="$PWD:$1/support:$LEAN_PATH"
for mod in Codec Framing Final Limits Price Cases; do
  lean -j1 -EhasSorry -o "$mod.olean" "$mod.lean"
done
RUN
