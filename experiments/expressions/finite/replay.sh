#!/usr/bin/env bash
set -euo pipefail
d=$(dirname "$0")
base="$d/../semigroups"
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ExpressionLibrary >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
cp "$base/Direct.lean" "$d"/*.lean "$out/"
cat "$base/laws.forms" "$base/clients.forms" "$d/finite.forms" >"$out/Trial.forms"
python3 scripts/forms.py emit "$out/Trial.forms" >"$out/Trial.lean"
python3 scripts/forms.py replay "$out/Trial.forms" "$out/Trial.lean" --explicit >"$out/explicit.log" 2>&1 ||
  { grep -m 3 -A 8 error: "$out/explicit.log" || tail -20 "$out/explicit.log"; exit 1; }
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in Direct Semantics Lengths Principles Trial Compare Cases; do
    lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
      { grep -m 3 -A 8 error: "$n.log" || tail -20 "$n.log"; exit 1; }
  done
  cat Semantics.log Principles.log Cases.log
' _ "$out"
diff -u - "$out/Cases.log" <<'EXPECTED'
(11, 7, 16)
(22, 13, 64)
(596, 67, 17179869184)
true
false
64
EXPECTED
