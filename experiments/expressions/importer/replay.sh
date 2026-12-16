#!/usr/bin/env bash
# Linux, from the repository development shell.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Applications.Selection.CoordinateQueries Examples.ProjectEntry Examples.ExpressionLibrary \
  >"$out/build.log" 2>&1 || { tail -15 "$out/build.log"; exit 1; }
cp "$d/../closure/Capture.lean" "$d/"*.lean "$d/"*.py "$out/"
lake env bash -eu -s "$out" <<'RUN'
export LEAN_PATH="$1:$LEAN_PATH"
(
  cd "$1"
  for f in Capture Readback Ordered Pinned Shadow Headers;do
    lean -j1 -EhasSorry -o "$f.olean" "$f.lean"
  done
)
python3 "$1/probe.py"
RUN
