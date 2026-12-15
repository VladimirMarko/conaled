#!/usr/bin/env bash
# Build only the direct client and shared library. No generated author inputs.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$1
mkdir "$out"
lake build Examples.BindingLibrary Examples.WordLibrary SquareKit.FirstOrderSubstitution \
  Examples.ProjectWords >"$out/build.log" 2>&1 ||
  { tail -18 "$out/build.log"; exit 1; }
cp "$d"/{World,Tape,Steps,Interface,Endpoint,Ordinary,Manual}.lean "$out"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for f in World Tape Steps Interface Endpoint Ordinary Manual; do
    lean -j1 -EhasSorry -o "$f.olean" "$f.lean"
  done
' _ "$out"
