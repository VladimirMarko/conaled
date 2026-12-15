#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ProjectEntry Examples.ExpressionLibrary Applications.Progress.SpineMaps \
  SquareKit.ProductStreams SquareKit.EquationTranspose SquareKit.GuardedStreamExecution \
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
cp "$base"/*.{lean,forms} "$d"/*.{lean,forms} "$out/"
build StreamEquations PairIO Baseline Changed StreamViews Feedback Plain
for name in Cross Rapid; do
  python3 scripts/forms-project.py emit "$out/$name.forms" "$out/$name"
  python3 scripts/forms-project.py replay "$out/$name.forms" "$out/$name" >"$out/$name.log"
  cp "$out/$name"/AuthorFile_*.lean "$out/"
done
build AuthorFile_Twin AuthorFile_Growth Installed ChangedCheck AuthorFile_Cross AuthorFile_Rapid Compare
for mutation in cycle old; do
  case "$mutation" in
    cycle) edit='s/(delay start (app cross recur))/(app cross recur)/'; marker="guarded user_body = true" ;;
    old) edit='s/(pair (succ (second s)) (succ (mul (first s) two)))/(pair (second s) (succ (first s)))/'; marker="user_cross (P_Growth.user_value i)" ;;
  esac
  sed "$edit" "$out/Rapid.forms" >"$out/Bad.forms"
  python3 scripts/forms-project.py emit "$out/Bad.forms" "$out/$mutation"
  cp "$out/$mutation/AuthorFile_Bad.lean" "$out/"
  if (cd "$out" && lean -j1 -EhasSorry AuthorFile_Bad.lean) >"$out/$mutation.log" 2>&1; then
    echo "Unexpected acceptance of $mutation" >&2
    exit 1
  fi
  grep -q 'error:' "$out/$mutation.log"
  grep -A10 "error:" "$out/$mutation.log" | grep -Fq "$marker"
done
RUN
