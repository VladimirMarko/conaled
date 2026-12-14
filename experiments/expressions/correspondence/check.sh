#!/usr/bin/env bash
# From the repository root. Use a fresh directory and only trusted Lean inputs.
set -euo pipefail
if (( $# < 2 || $# > 3 )); then
  echo "usage: bash $0 source.forms new-directory [translation.lean]" >&2
  exit 2
fi
d=$(dirname "$0")
mkdir "$2"
out=$(realpath "$2")
mkdir "$out/support" "$out/live"
cp "$1" "$out/input.forms"
cp "$d"/{Source,Reader,Check}.lean "$out/support/"
cp "$d/Client.lean" "$out/live/"
if (( $# == 3 )); then
  cp "$3" "$out/live/Project.lean"
else
  python3 scripts/forms.py emit "$out/input.forms" >"$out/live/Project.lean"
fi
lake build Examples.ExpressionLibrary SquareKit.Internal.GraphArtifactEquality >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
lake env bash -eu -c '
  compile() {
    lean -EhasSorry -j1 -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
      { grep -m 3 -A 8 error: "$1.log" || tail -20 "$1.log"; exit 1; }
  }
  cd "$1/support"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  compile Source
  compile Reader
  compile Check
  (cd ../live; compile Project)
  lean -EhasSorry -j1 --run Check.lean "$1/input.forms" "$1/live"
  cd ../live
  export LEAN_PATH="$PWD:$LEAN_PATH"
  compile Choice
  compile Client
  cat Client.log
' _ "$out"
