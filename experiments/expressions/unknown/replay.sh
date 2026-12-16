#!/usr/bin/env bash
# Run at repository root.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.IndependentPacket Examples.IncrementalDependentCompositionalTrial \
  SquareKit.DependentTheoryMaps.Site SquareKit.DependentPairAdministrativeCompilation \
  Examples.NativeBitRetraction Examples.NativeBitReflection Examples.NativeBitWordOverlap \
  SquareKit.DependentPairTemplates SquareKit.DependentTemplateSemantics \
  >"$out/build.log" 2>&1 || { tail -20 "$out/build.log"; exit 1; }
cp -r "$d"/{ordinary,library,file,*.lean,*.py,*.need} scripts/forms.py "$out/"
cp "$d"/../graft/{Replay,Calls,Position,Translate,Author}.lean "$d"/../graft/packet.py "$out/"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
build() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean"
}
for n in Replay Calls Position Translate Author Sections Schema Recover Deploy Offer Boundary Ordinary Library; do
  build "$n"
done
python3 -B offer_test.py
python3 -B offer.py sample.need --detail red
for mode in ordinary library file; do
  (
    cd "$mode"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    cp ../Intent.lean .
    if test "$mode" = file; then python3 -B ../offer.py trial.need --detail oak --emit Trial.lean; fi
    build Trial
    build Intent
    echo "Passed $mode with plan, selection, argument, both calls and both values"
  )
done
sed 's/^(supply field .*/(supply field auto)/' file/trial.need >auto.need
python3 -B offer.py auto.need --emit Auto.lean
cmp Auto.lean file/Trial.lean
# Changing review is type-correct. The independent check must still fail.
mkdir wrong
sed 's/^(review oak)/(review ash)/' auto.need >wrong/other.need
(
  cd wrong
  export LEAN_PATH="$PWD:$LEAN_PATH"
  python3 -B ../offer.py other.need --emit Trial.lean
  build Trial
  cp ../Intent.lean .
  if lean -j1 -EhasSorry Intent.lean >error 2>&1; then exit 1; fi
  grep -q 'rfl' error
)
RUN
