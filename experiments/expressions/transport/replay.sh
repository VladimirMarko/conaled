#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ProjectEntry Examples.ExpressionLibrary Applications.Progress.SpineMaps \
  SquareKit.ProductStreams SquareKit.EquationTranspose Examples.ConstantSheafStreams \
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
build StreamEquations PairIO Baseline Changed StreamViews Lift Routes OrdinaryRoute
for name in Observe; do
  python3 scripts/forms-project.py emit "$out/$name.forms" "$out/$name"
  python3 scripts/forms-project.py replay "$out/$name.forms" "$out/$name" >"$out/$name.log"
  cp "$out/$name"/AuthorFile_*.lean "$out/"
done
build AuthorFile_Twin Installed AuthorFile_Observe Clients
sed '/^(prove noFinal/d' "$out/Observe.forms" >"$out/Bad.forms"
echo '(prove strong () (Final (delta space) Bit) (transfer (delta space) Bit (finiteWindow zero)))' >>"$out/Bad.forms"
python3 scripts/forms-project.py emit "$out/Bad.forms" "$out/bad"
cp "$out/bad/AuthorFile_Bad.lean" "$out/"
if (cd "$out" && lean -j1 -EhasSorry AuthorFile_Bad.lean) >"$out/bad.log" 2>&1; then
  echo 'Unexpected acceptance of finite premise' >&2
  exit 1
fi
grep -q 'error:' "$out/bad.log"
grep -q 'user_finiteWindow Nat.zero' "$out/bad.log"
grep -q 'Bool (Fin Nat.zero)' "$out/bad.log"
grep -q 'Bool ℕ' "$out/bad.log"
RUN
