#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.IndependentPacket Examples.IncrementalDependentCompositionalTrial \
  SquareKit.DependentTheoryMaps.Site SquareKit.DependentPairAdministrativeCompilation \
  Examples.NativeBitRetraction Examples.NativeBitReflection Examples.NativeBitWordOverlap \
  >"$out/build.log" 2>&1 || { tail -15 "$out/build.log";exit 1; }
cp -r "$d"/{*.lean,manual,computed,inspection} "$out/"
cp "$d"/../graft/{Replay,Calls,Translate,Position,Author}.lean "$out/"
cp "$d"/../unknown/{Sections,Recover}.lean "$out/"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
build() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean"
}
for n in Replay Calls Position Translate Author Sections Recover Joint Candidates Collision \
  Uniform Signals ChoiceReport Question Start Challenge Manual Computed;do build "$n";done
build Reports >actual
cmp inspection actual
cat actual
for route in manual computed;do
  (
    cd "$route"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    cp ../Intent.lean .
    build Trial
    build Intent
  )
done
RUN
