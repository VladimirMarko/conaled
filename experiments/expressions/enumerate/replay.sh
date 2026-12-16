#!/usr/bin/env bash
# In the repository shell at the root.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build SquareKit.FirstOrderReduction >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
bash "$d/../derivation/replay.sh" >"$out/derivation.log" 2>&1 ||
  { tail -16 "$out/derivation.log"; exit 1; }
base=$(sed -n '1s/^Evidence in //p' "$out/derivation.log")
cp "$d"/{Code,Search,Supply,Labels,Charge,Peak}.lean "$out/"
lake env bash -eu -s "$out" "$d" "$base" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
build() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean"
}
for m in Code Search Supply Labels Charge Peak;do build "$m";done
for m in Triple Turn;do
  dir=$(sed -n '1s/^Evidence in //p' "$3/$m.log")
  mkdir "$m"
  cp "$2/Focus.lean" "$2/Seek$m.lean" "$m/"
  (
    cd "$m"
    export LEAN_PATH="$PWD:$dir/project:$dir/support:$LEAN_PATH"
    build Focus
    build "Seek$m"
  )
done
RUN
