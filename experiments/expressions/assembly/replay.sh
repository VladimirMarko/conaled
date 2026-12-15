#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.StackAssembly Examples.WordNetwork Applications.Resources.FirstOrderSharing \
  SquareKit.FirstOrderRestriction Applications.Stack.Uniform >"$out/build.log" 2>&1 ||
  { tail -16 "$out/build.log"; exit 1; }
cp "$here/../family/Family.lean" "$here/../law/Repeated.lean" \
  "$here/../sharing"/{Emit,Price,Bounds,Controls}.lean "$here/../addition/Binary.lean" "$here/Bench.lean" "$out/"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in Family Repeated Emit Price Bounds Controls Binary; do
  lean -j1 -EhasSorry -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 ||
    { tail -12 "$mod.log"; exit 1; }
done
lean -j1 -EhasSorry -o Bench.olean Bench.lean
RUN
