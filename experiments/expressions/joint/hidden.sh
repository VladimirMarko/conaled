#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
# Baseline after run.sh, expanded proof, materialization, frontier.
d=$(realpath "$(dirname "$0")")
old=$(realpath "$1")
expanded=$(realpath "$2")
o=$(realpath "$3")
r=$(realpath "$4")
t=$(mktemp -d)
echo "Hidden in $t"
mkdir "$t"/{Examples,exact,projected}
find "$r/ref/Examples" -mindepth 1 -maxdepth 1 ! -name 'ScopeLibrary.*' ! -name 'ExpressionLibrary.*' -exec ln -s -t "$t/Examples" {} +
cp "$r/ref/Examples/"{ScopeLibrary,ExpressionLibrary}.lean "$t/Examples/"
sed -i '/^def binaryMeaning /,+1s/\bA\b/Carrier/g' "$t/Examples/ScopeLibrary.lean"
cp "$old/base/Project.lean" "$t/"
cp "$d/"{Hidden,Unseen}.lean "$t/exact/"
cp "$d/Exposed.lean" "$t/projected/"
sed 's/using exactRows/using projected/' "$d/Hidden.lean" >"$t/projected/Hidden.lean"
lake env bash -eu -s "$t" "$old/proof" "$expanded" "$o" "$r" <<'RUN'
t=$1
cd "$t"
lib="$t:$5/support:$4/ref:$LEAN_PATH"
compile() {
  for m in "$@";do
    lean -j1 -EhasSorry -M6144 -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { head -12 "$m.log"|cut -c1-180;exit 1; }
  done
}
export LEAN_PATH="$lib"
compile Examples/ScopeLibrary Examples/ExpressionLibrary Project
cd "$t/exact"
export LEAN_PATH="$PWD:$2:$lib"
compile Hidden Unseen
cd "$t/projected"
export LEAN_PATH="$PWD:$3:$lib"
compile Hidden Exposed
RUN
