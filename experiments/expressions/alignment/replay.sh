#!/usr/bin/env bash
# Supply evidence directories from draw, challenge and extension in that order.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Alignment evidence in $out"
cp "$d/"*.lean "$out/"
lake env bash -eu -s "$out" "$(realpath "$1")" "$(realpath "$2")" "$(realpath "$3")" <<'RUN'
cd "$1"
export LEAN_PATH="$1:$4:$2/base:$3:$2/translation:$LEAN_PATH"
for f in Alignment Target Imprints Move Canonical Selection AlignmentRun; do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean"
done
lean -j1 -EhasSorry --run AlignmentRun.lean
# Moving the body to an unbound child would need an impossible slot map.
cat >Bad.lean <<'BAD'
import Move
open Weaving
#check (Equiv.refl (Fin 0) : Fin (sig.binds (.inr ()) (0 : Fin 3)) ≃ Fin (sig.binds (.inr ()) (1 : Fin 3)))
BAD
if lean -j1 -EhasSorry Bad.lean >Bad.log 2>&1; then
  echo 'accepted an empty slot map' >&2
  exit 1
fi
grep -F 'Fin 0' Bad.log
grep -F 'sig.binds' Bad.log
grep -F 'Type mismatch' Bad.log
if grep -q 'PANIC' Bad.log; then exit 1; fi
RUN
