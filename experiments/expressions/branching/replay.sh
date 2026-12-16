#!/usr/bin/env bash
# Pass the evidence directory from the finite replay.
set -euo pipefail
prev=$(realpath "$1")
test -s "$prev/Fork.olean"
out=$(mktemp -d)
echo "Branching in $out"
cp "$(dirname "$0")"/*.lean "$out/"
lake build Mathlib.Algebra.Category.Semigrp.Basic SquareKit.Internal.RepresentableClassification \
  SquareKit.SheafQuantifier SquareKit.SheafDecidableEquality SquareKit.ListInitial.Presheaves \
  Mathlib.CategoryTheory.Category.Preorder Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes \
  >"$out/build.log" 2>&1 || { tail -20 "$out/build.log";exit 1; }
lake env bash -eu -s "$out" "$prev" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$LEAN_PATH"
for n in ConeModels LetterTests JointViews MergingBand ForkLogic;do
  lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
    { head -24 "$n.log";exit 1; }
  cat "$n.log"
done
cat >Limits.lean <<'LEAN'
import ForkLogic
#print axioms Cut.Fork.observed
#print axioms Cut.Fork.no_counter
#print axioms Branch.observable
#print axioms Branch.no_splitting
#print axioms Branch.no_extraction
#print axioms Branch.complete
#print axioms Branch.band_rejected
LEAN
lean -j1 -EhasSorry Limits.lean
RUN
