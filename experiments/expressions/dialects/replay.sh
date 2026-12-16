#!/usr/bin/env bash
set -eu
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
echo "Evidence in $out"
cp "$src"/*.{lean,slean,alike,part,py} "$out/"
lake env bash -eu -c '
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
python3 -B test_surface.py
python3 -B surface.py Corpus.slean Surface.lean >lean.calls
python3 -B surface.py Corpus.alike Other.lean >agda.calls
cmp Surface.lean Other.lean
cmp lean.calls agda.calls
cat lean.calls
grep -F "(decl1 h0 h1 h2)" lean.calls
grep -F "(decl3 hB h0 h1 h2 h3 h4 h6)" lean.calls
sed "\$s/transport B q (transport B p u)/transport B p (transport B q u)/" Corpus.slean >Reverse.slean
python3 -B surface.py Reverse.slean Reverse.lean
sed "s/import Surface/import Reverse/" Compare.lean >Mismatch.lean
for f in Root Ordinary Surface Compare Reverse; do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean"
done
if lean -j1 -EhasSorry Mismatch.lean >failure 2>&1; then
  echo "Unexpected agreement on reversed loop operands" >&2
  exit 1
fi
grep -F "@Baseline.loop" failure
wc -c Corpus.* Ordinary.lean Surface.lean
' _ "$out"
