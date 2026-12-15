#!/usr/bin/env bash
# From the repository root in the project shell on Linux.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Applications.Selection.CoordinateQueries Examples.ProjectEntry Examples.ExpressionLibrary \
  >"$out/build.log" 2>&1 || { tail -15 "$out/build.log"; exit 1; }
cp "$d"/{Capture,Resolve}.lean "$out"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for mod in Capture Resolve; do
    lean -j1 -EhasSorry -o "$mod.olean" "$mod.lean"
  done
' _ "$out"
lake env bash "$d/matrix.sh"
lake env python3 "$d/owner.py" "$d/../session/session.py"
