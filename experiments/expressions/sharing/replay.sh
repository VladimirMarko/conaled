#!/usr/bin/env bash
# Run from the repository root. This path never executes the direct lowering.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
law=$here/../law
family=$here/../family
out=$(mktemp -d)
echo "Evidence in $out"

bash "$family/check.sh" "$family/trial.forms" "$out/base" >"$out/base.log" 2>&1 ||
  { tail -15 "$out/base.log"; exit 1; }
support=$out/base/support
lake build Applications.Resources.FirstOrderSharing SquareKit.FirstOrderRestriction \
  Applications.Stack.PrimitiveCalls Applications.Stack.Uniform SquareKit.FirstOrderComparison \
  >"$out/build.log" 2>&1 || { tail -15 "$out/build.log"; exit 1; }
cp "$here"/{Emit,Price,Bounds,Controls}.lean "$law"/{Separation,Repeated}.lean "$support/"
cp "$law/author.forms" "$out/nested2.forms"
sed '/^(def steps /c (def steps () Times (leafOf Letter red))' "$out/nested2.forms" >"$out/nested1.forms"
for k in 1 2; do
  sed '/^(def example /c (def example () Term (local Letter xref (cat (More Letter) t t)))' \
    "$out/nested$k.forms" >"$out/duplicate$k.forms"
done
sed 's/u (outer (More Letter) t)/(outer (More Letter) t) u/' "$out/nested1.forms" >"$out/swap.forms"
sed '/^(def example /c (def example () Term (local Letter (local Letter xref (cat (More Letter) t t)) (outer Letter yref)))' \
  "$out/nested2.forms" >"$out/discard.forms"
# Keep the declared count, but use a different count for both handler and law.
sed '/^(def certified /i (def fewer () Times (leafOf Letter red))
/^(def certified /s/ steps)/ fewer)/g' "$out/duplicate2.forms" >"$out/stale.forms"
tree='(leafOf Letter red)'
for _ in {1..6}; do tree="(forkOf Letter $tree $tree)"; done
sed "/^(def steps /c (def steps () Times $tree)" "$out/duplicate2.forms" >"$out/large.forms"
for input in "$out"/*.forms; do
  dir=${input%.forms}
  mkdir "$dir"
  python3 scripts/forms.py emit "$input" >"$dir/Project.lean"
  cp "$law"/{Recovered,LawClient,Iteration}.lean "$family/Installation.lean" "$here/InstalledShare.lean" "$dir/"
done
cp "$here"/{Ordinary,OrdinaryCore}.lean "$out/nested2/"

lake env bash -eu -s "$out" "$support" <<'BASH'
out=$1
support=$2
export LEAN_PATH="$support:$LEAN_PATH"
compile() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { head -18 "$1.log"; exit 1; }
}
cd "$support"
for mod in Separation Repeated Emit Price Bounds Controls; do compile "$mod"; done
run() (
  echo "$1"
  cd "$out/$1"
  time compile Project
  time lean -j1 -EhasSorry --run "$support/Check.lean" "$out/$1.forms" "$PWD" --law
  export LEAN_PATH="$PWD:$LEAN_PATH"
  time for mod in Selected Installation Recovered LawClient Iteration; do compile "$mod"; done
  if [[ $1 == stale ]]; then
    sed '/^theorem active /q' InstalledShare.lean >Stale.lean
    echo 'end ScopedSharing' >>Stale.lean
    if lean -j1 -EhasSorry Stale.lean >reject.log 2>&1; then
      echo 'accepted stale count'
      exit 1
    fi
    grep -F 'quote_count user_steps' reject.log
    grep -F 'plan.action = repeated (leaves user_steps)' reject.log
    return
  fi
  time compile InstalledShare
  grep -Fx "cost $2" InstalledShare.log || { cat InstalledShare.log; exit 1; }
  if [[ $# == 3 ]]; then grep -Fx "order $3" InstalledShare.log; fi
  if [[ $1 == nested2 ]]; then compile OrdinaryCore; compile Ordinary; fi
)
# Count, selective calls and instructions, eager calls and instructions, output length.
run large      '64 65 1107 65 1107 0'
run duplicate1 '1 2 36 2 36 4'
run duplicate2 '2 3 53 3 53 8'
run nested1    '1 5 83 5 83 14' '01010010100101 00000000000000'
run swap       '1 5 83 5 83 14' '01010101001010 00000000000000'
run nested2    '2 10 173 10 173 74'
run discard    '2 0 2 4 90 1'
run stale
BASH
