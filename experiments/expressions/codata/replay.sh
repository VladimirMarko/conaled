#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ProjectEntry Examples.ExpressionLibrary Applications.Progress.SpineMaps \
  SquareKit.ProductStreams SquareKit.EquationTranspose >"$out/build.log" 2>&1 ||
  { tail -16 "$out/build.log"; exit 1; }

lake env bash -eu -s "$d" "$out" <<'RUN'
d=$1
out=$2
export LEAN_PATH="$out:$LEAN_PATH"
build() (
  cd "$out"
  for m in "$@"; do
    lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { tail -15 "$m.log"; exit 1; }
  done
)
cp "$d"/*.lean "$out/"
build StreamEquations PairIO Baseline Changed StreamViews
for name in Twin Growth; do
  python3 scripts/forms-project.py emit "$d/$name.forms" "$out/$name"
  cp "$out/$name/AuthorFile_$name.lean" "$out/"
done
python3 "$d/check.py" "$out"
build AuthorFile_Twin AuthorFile_Growth Installed ChangedCheck
RUN
