#!/usr/bin/env bash
# Run in the repository shell at the root.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.EquationSelection >"$out/build.log" 2>&1 ||
  { tail -12 "$out/build.log"; exit 1; }
trial() {
  local base=$1 name=$2
  bash "$d/../$base/replay.sh" >"$out/$name.log" 2>&1 ||
    { tail -12 "$out/$name.log"; exit 1; }
  local dir
  dir=$(sed -n '1s/^Evidence in //p' "$out/$name.log")
  cp "$d/LiftRecipe.lean" "$d/$name.lean" "$dir/project/"
  lake env bash -eu -s "$dir" "$name" <<'RUN'
cd "$1/project"
export LEAN_PATH="$PWD:$1/support:$LEAN_PATH"
lean -j1 -EhasSorry -o LiftRecipe.olean LiftRecipe.lean
lean -j1 -EhasSorry -o "$2.olean" "$2.lean"
RUN
}
trial relative Triple
trial restore Turn
