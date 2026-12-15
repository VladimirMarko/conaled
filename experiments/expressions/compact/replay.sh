#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.CompactSupport >"$out/build.log" 2>&1 ||
  { tail -16 "$out/build.log"; exit 1; }
bash "$here/../partial/replay.sh" >"$out/partial.log" 2>&1 ||
  { tail -12 "$out/partial.log"; exit 1; }
base=$(sed -n 's/^Full project in //p' "$out/partial.log")
test -f "$base/project/Dead.olean"
echo "Full project in $base"
cp "$here"/{Keep,Stats}.lean "$base/project/"
lake env bash -eu -s "$base" <<'RUN'
cd "$1/project"
export LEAN_PATH="$PWD:$1/support:$LEAN_PATH"
for mod in Keep Stats; do
  lean -j1 -EhasSorry -o "$mod.olean" "$mod.lean"
done
RUN
