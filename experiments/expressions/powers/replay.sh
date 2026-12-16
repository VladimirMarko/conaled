#!/usr/bin/env bash
# Replay the unrestricted and original binary routes before adding the alternative.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.PowerActions >"$out/build.log" 2>&1 ||
  { tail -12 "$out/build.log"; exit 1; }
bash "$d/../addition/replay.sh" >"$out/addition.log" 2>&1 ||
  { tail -15 "$out/addition.log"; exit 1; }
add=$(sed -n '1s/^Evidence in //p' "$out/addition.log")
base=$(sed -n 's/^Uniform in //p' "$out/addition.log")
test -f "$base/base/support/Controls.olean" || { echo "Missing uniform support in $out/addition.log" >&2; exit 1; }
cp "$d/"{Strategy,Charge}.lean "$out/"
lake env bash -eu -s "$out" "$add" "$base" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$3/base/support:$LEAN_PATH"
for m in Strategy Charge; do
  lean -j1 -EhasSorry -o "$m.olean" "$m.lean"
done
RUN
