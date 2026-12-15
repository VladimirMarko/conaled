#!/usr/bin/env bash
# Run from the repository root. Keep the unrestricted compiler independently usable.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
sharing=$here/../sharing
out=$(mktemp -d)
echo "Evidence in $out"
time bash "$sharing/replay.sh" >"$out/uniform.log" 2>&1 ||
  { tail -20 "$out/uniform.log"; exit 1; }
base=$(sed -n '1s/^Evidence in //p' "$out/uniform.log")
echo "Uniform in $base"
lake build SquareKit.FirstOrderRepresentation >"$out/build.log" 2>&1 ||
  { tail -12 "$out/build.log"; exit 1; }
cp "$here"/*.lean "$out/"
# Increase the author's count while keeping the exact nested program.
mkdir "$out/four"
sed '/^(def steps /c (def steps () Times (forkOf Letter (forkOf Letter (leafOf Letter red) (leafOf Letter blue)) (forkOf Letter (leafOf Letter red) (leafOf Letter blue))))' \
  "$base/nested2.forms" >"$out/four.forms"
python3 scripts/forms.py emit "$out/four.forms" >"$out/four/Project.lean"
cp "$base/nested2"/{Installation,Recovered,LawClient,Iteration,InstalledShare}.lean "$out/four/"
lake env bash -eu -s "$out" "$base" <<'RUN'
out=$1
base=$2
cd "$out"
export LEAN_PATH="$out:$base/base/support:$LEAN_PATH"
compile() {
  time lean -j1 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { head -20 "$1.log"; exit 1; }
}
for m in Binary Prices Growth CopyCost; do compile "$m"; done
cat CopyCost.log
grep -Fx '4 (26, (461, (18247, 5702))) (22, (345, (7981, 5702)))' CopyCost.log
for k in 1 2; do
  (
    cd "$base/nested$k"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    cp "$out/InstalledFast.lean" .
    compile InstalledFast
    cat InstalledFast.log
  )
done
grep -Fx 'binary 1 5 74 5 83 14' "$base/nested1/InstalledFast.log"
grep -Fx 'binary 2 10 153 10 173 74' "$base/nested2/InstalledFast.log"
(
  cd "$out/four"
  compile Project
  time lean -j1 -EhasSorry --run "$base/base/support/Check.lean" "$out/four.forms" "$PWD" --law
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Selected Installation Recovered LawClient Iteration InstalledShare; do compile "$m"; done
  cp "$out/InstalledFast.lean" .
  compile InstalledFast
  grep -Fx 'binary 4 22 345 26 461 5702' InstalledFast.log || { cat InstalledFast.log; exit 1; }
)
cd "$base/swap"
export LEAN_PATH="$PWD:$LEAN_PATH"
sed '/^theorem shape /q' "$out/InstalledFast.lean" >Wrong.lean
echo 'end ScopedSharing.Fast' >>Wrong.lean
if lean -j1 -EhasSorry Wrong.lean >reject.log 2>&1; then
  echo 'accepted a reversed body'
  exit 1
fi
grep -F 'chosen = nested' reject.log
RUN
