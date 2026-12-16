#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$d/../codata
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ProjectEntry Examples.ExpressionLibrary Applications.Progress.SpineMaps \
  SquareKit.ProductStreams SquareKit.Internal.GraphEmission >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
lake env bash -eu -s "$d" "$base" "$out" <<'RUN'
d=$1
base=$2
out=$3
build() (
  cd "$1"
  shift
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in "$@"; do
    lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { head -20 "$m.log"; exit 1; }
  done
)
reject() (
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  if lean -j1 -EhasSorry "$2.lean" >"$2.log" 2>&1; then
    echo "Unexpected acceptance of $2" >&2
    exit 1
  fi
  test "$(grep -c 'error' "$2.log")" = 2
  grep -Fq "BEq (List $3)" "$2.log"
  grep -Fq "Repr (List $3)" "$2.log"
)
cp "$d/Minimal.in" "$out/Minimal.lean"
reject "$out" Minimal State
sed -e 's/a == b/(a : List (Nat × Nat)) == (b : List (Nat × Nat))/' \
  -e 's/reprStr a/reprStr (a : List (Nat × Nat))/' "$d/Minimal.in" >"$out/Ascribed.lean"
reject "$out" Ascribed State
sed 's/^def State/abbrev State/' "$d/Minimal.in" >"$out/Transparent.lean"
build "$out" Transparent
cp "$base"/{PairIO,StreamEquations,Changed}.lean "$out/"
build "$out" PairIO StreamEquations Changed
export LEAN_PATH="$out:$LEAN_PATH"
python3 scripts/forms-project.py emit "$base/Growth.forms" "$out/original"
python3 scripts/forms-project.py replay "$base/Growth.forms" "$out/original" >"$out/ok.log"
cp -R "$out/original" "$out/transparent"
sed -i 's/^def user_State /abbrev user_State /' "$out/transparent/AuthorFile_Growth.lean"
if python3 scripts/forms-project.py replay "$base/Growth.forms" "$out/transparent" >"$out/stale.log" 2>&1; then
  echo 'Unexpected acceptance of altered translation' >&2
  exit 1
fi
grep -Fxq 'stale translation' "$out/stale.log"
for mode in original transparent; do
  t=$out/$mode
  cp "$base/ChangedCheck.lean" "$d"/*.lean "$t/"
  build "$t" AuthorFile_Growth ChangedCheck Views Clients Inspect
done
reject "$out/original" Automatic user_State
build "$out/original" Separate
build "$out/transparent" Automatic Shared
grep -Fq 'AliasClients.ambient uses [Prod, Nat, PairViews.Focus.read, PairViews.left]' "$out/original/Inspect.log"
sed '/^AliasClients.ambient uses /s/PairViews.left/AliasClients.right/' "$out/original/Inspect.log" |
  cmp - "$out/transparent/Inspect.log"
RUN
