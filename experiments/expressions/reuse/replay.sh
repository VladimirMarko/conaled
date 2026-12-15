#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ExpressionLibrary \
  SquareKit.Internal.GraphArtifactEquality >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
mkdir "$out/support"
cp "$d"/{Inspect,Suggest,Choice}.lean "$d/../correspondence"/{Source,Reader}.lean \
  "$d/assist.py" scripts/forms.py "$out/support/"
lake env bash -eu -c '
  d=$1
  out=$2
  shift 2
  export LEAN_PATH="$out/support:$LEAN_PATH"
  (
    cd "$out/support"
    for n in Source Reader Choice Inspect Suggest; do
      lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
        { tail -20 "$n.log"; exit 1; }
    done
  )
  if (($#)); then
    python3 "$out/support/assist.py" "$@"
  else
    PYTHONPATH="$out/support" python3 "$d/trial.py" "$out"
  fi
' _ "$d" "$out" "$@"
