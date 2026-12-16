#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ProjectEntry Examples.ExpressionLibrary Applications.Progress.SpineMaps \
  SquareKit.ProductStreams SquareKit.EquationTranspose \
  >"$out/build.log" 2>&1 || { tail -16 "$out/build.log"; exit 1; }

lake env bash -eu -s "$d" "$out" <<'RUN'
d=$1
out=$2
base=$d/../codata
export LEAN_PATH="$out:$LEAN_PATH"
build() (
  cd "$out"
  for m in "$@"; do
    lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { tail -15 "$m.log"; exit 1; }
  done
)
cp "$base"/{PairIO,StreamEquations,StreamViews,Baseline,Installed}.lean "$d"/*.lean "$out/"
build StreamEquations PairIO Baseline StreamViews Pulls
python3 scripts/forms-project.py emit "$base/Twin.forms" "$out/source"
python3 scripts/forms-project.py replay "$base/Twin.forms" "$out/source" >"$out/source.log"
cp "$out/source/AuthorFile_Twin.lean" "$out/"
build AuthorFile_Twin Installed Gaps Controls Schedule Report
(cd "$out" && lean -j1 -EhasSorry --run Report.lean >rows)
python3 "$d/oracle.py" <"$out/rows"
RUN
