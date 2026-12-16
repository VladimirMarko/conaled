#!/usr/bin/env bash
# Run from the repository root.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.IndependentPacket Examples.IncrementalDependentCompositionalTrial \
  SquareKit.DependentTheoryMaps.Site SquareKit.DependentPairAdministrativeCompilation \
  >"$out/build.log" 2>&1 || { tail -20 "$out/build.log"; exit 1; }
cp -r "$d"/{direct,shared,file,*.lean,*.py,*.packet} scripts/forms.py "$out/"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
build() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean"
}
for n in Replay Calls Position Translate Author Commutation; do build "$n"; done
python3 -B checks.py
for mode in direct shared file; do
  (
    cd "$mode"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    cp ../Intent.lean .
    if test "$mode" = file; then python3 -B ../packet.py trial.packet Trial.lean; fi
    build Trial
    build Intent
    echo "Passed $mode with plan, selection, instantiated syntax and both indices"
  )
done
RUN
