#!/usr/bin/env bash
set -euo pipefail
d=$(dirname "$0")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ExpressionLibrary >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
cp "$d"/{AfterDirect.lean,Reference.lean,Agreement.lean,after.forms} "$out/"
python3 scripts/forms.py emit "$out/after.forms" >"$out/After.lean"
python3 scripts/forms.py replay "$out/after.forms" "$out/After.lean" --explicit >"$out/explicit.log" 2>&1 ||
  { tail -20 "$out/explicit.log"; exit 1; }
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for name in AfterDirect After Reference Agreement; do
    lean -EhasSorry -j1 -o "$name.olean" "./$name.lean" >"$name.log" 2>&1 ||
      { grep -m 3 -A 8 error: "$name.log" || tail -20 "$name.log"; exit 1; }
  done
  cat Agreement.log
' _ "$out"
