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
  for n in Direct Semantics Lengths Principles Trial Compare Cases Positive Weak Fork Extract Search Streams Bits; do
    lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
      { grep -m 3 -A 8 error: "$n.log" || tail -20 "$n.log"; exit 1; }
  done
  cat Semantics.log Principles.log Cases.log
  cat Positive.log Weak.log Fork.log Extract.log Search.log Streams.log Bits.log >positive.log
  cat positive.log
  if grep -Fq Classical.choice positive.log; then
    echo "Unexpected classical choice in constructive checks" >&2
    exit 1
  fi
' _ "$out"
diff -u - "$out/Cases.log" <<'EXPECTED'
(11, 7, 16)
(22, 13, 64)
(596, 67, 17179869184)
true
false
64
EXPECTED

for claim in positive_iff Fork.observed Fork.no_counter all_positive stable_iff complete_of_positive \
    produce_sound check_sound find_clue canProduce_iff authored_failure eqStreams findColumn_iff; do
  grep -Fq "'Cut.$claim'" "$out/positive.log" || { echo "Missing axiom report for $claim" >&2; exit 1; }
done
grep -E "^(some |none|false|true)" "$out/Streams.log" >"$out/results"
diff -u - "$out/results" <<'EXPECTED'
some ([false, true], 7, true)
none
none
none
some ([false, false], 7, true)
false
EXPECTED
