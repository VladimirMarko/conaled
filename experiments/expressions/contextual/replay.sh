#!/usr/bin/env bash
# From the repository root in the project shell.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ExpressionLibrary SquareKit.Internal.GraphArtifactEquality \
  >"$out/build.log" 2>&1 || { tail -15 "$out/build.log"; exit 1; }
cp "$d"/../correspondence/{Source,Reader}.lean "$d"/../reuse/{Choice,Inspect,Suggest}.lean \
  "$d"/../reuse/assist.py scripts/forms.py "$d"/{*.forms,*.py,*.lean} "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in Source Reader Choice Inspect Suggest InspectGoal;do
    lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
      { tail -16 "$n.log"; exit 1; }
  done
  python3 -B checks.py
' _ "$out"
python3 -B scripts/forms.py check "$out/expected.forms"
