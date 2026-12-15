#!/usr/bin/env bash
# From the repository root. Every generated Project has its own import directory.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
family=$d/../family
out=$(mktemp -d)
echo "Evidence in $out"
mkdir "$out/sources"
cp "$d"/*.lean "$d/author.forms" "$family"/{Installation,Client}.lean "$out/sources/"
d=$out/sources
bash "$family/check.sh" "$family/trial.forms" "$out/base" >"$out/support.log" 2>&1 ||
  { tail -15 "$out/support.log"; exit 1; }
lake build SquareKit.FirstOrderComparison Applications.Stack.PrimitiveCalls >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
cp "$d"/{Separation,Repeated}.lean "$out/base/support"

# Independent finite spelling. Omit the author's law and execution proof.
unroll() {
  local seed='(p lhs (ignore A a))' expr i
  expr="(f $seed $seed)"
  for ((i=0; i<$2; i++)); do expr="(p rhs (newSlot A $expr))"; done
  sed -e '/^(use Trees /,/^(prove activeLaw /d' -e "s/^      (active A f .*/      $expr)))/" \
    -e '/^(def eval /,/^(def Result /{ /^(def Result /!d; }' -e '/^(prove verified /,$d' "$1"
}

for n in 1 2; do
  cp "$d/author.forms" "$out/nested$n.forms"
  if (( n == 1 )); then
    sed -i '/^(def steps /c (def steps () Times (leafOf Letter red))' "$out/nested$n.forms"
  fi
  sed '/^(def example /c (def example () Term (local Letter xref (cat (More Letter) t t)))' \
    "$out/nested$n.forms" >"$out/duplicate$n.forms"
  for name in nested duplicate; do
    unroll "$out/$name$n.forms" "$n" >"$out/finite-$name$n.forms"
  done
done

sed '/^(def active ()/a (def alternative () H active)
s/      (active A f (p lhs/      (alternative A f (p lhs/' "$d/author.forms" >"$out/alias.forms"
sed '/^(prove activeLaw /i (prove aliasLaw () (Natural active) (reason H Natural certified))' \
  "$d/author.forms" >"$out/requested.forms"
sed '/^(prove activeLaw /s/(reason H Natural certified)/aliasLaw/' \
  "$out/requested.forms" >"$out/reselected.forms"
for input in "$out"/*.forms; do
  dir=${input%.forms}
  mkdir "$dir"
  python3 scripts/forms.py emit "$input" >"$dir/Project.lean"
  cp "$d/Installation.lean" "$dir"
done
python3 scripts/forms.py replay "$d/author.forms" "$out/nested2/Project.lean" --explicit \
  >"$out/ordinary.log" 2>&1 || { tail -10 "$out/ordinary.log"; exit 1; }

lake env bash -eu -s "$out" "$d" <<'BASH'
out=$1
d=$2
cd "$out/base/support"
export LEAN_PATH="$PWD:$LEAN_PATH"
compile() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { grep -m 3 -A 6 error: "$1.log" || tail -16 "$1.log"; exit 1; }
}
check() {
  lean -j1 -EhasSorry --run Check.lean "$out/$1.forms" "$out/$2" "${@:3}"
}
reject() {
  local log=$out/$1.log pattern=$2
  shift 2
  if "$@" >"$log" 2>&1; then echo "unexpected acceptance $log"; exit 1; fi
  grep -F "$pattern" "$log" || { tail -12 "$log"; exit 1; }
}
compile Separation
compile Repeated
for name in nested1 nested2 duplicate1 duplicate2; do
  for route in finite- ""; do
    target=$route$name
    echo "$target"
    time (cd "$out/$target"; compile Project)
    if [[ $route ]]; then
      time check "$target" "$target"
      cp "$d/Client.lean" "$out/$target"
    else
      time check "$target" "$target" --law
      cp "$d"/{Recovered,LawClient,Compare,Iteration,Dispatch}.lean "$out/$target"
      sed 's/def selected /def unrolled /' "$out/finite-$name/Selected.lean" >"$out/$target/Unrolled.lean"
    fi
    time (
      cd "$out/$target"
      export LEAN_PATH="$PWD:$LEAN_PATH"
      compile Selected
      compile Installation
      if [[ $route ]]; then
        compile Client
      else
        compile Recovered
        compile LawClient
      fi
    )
    if [[ ! $route ]]; then
      (cd "$out/$target"; export LEAN_PATH="$PWD:$LEAN_PATH"
        compile Unrolled; compile Compare; compile Iteration; compile Dispatch
        cat Dispatch.log)
    fi
  done
done

# Keep the code fixed, but replace the selected tree by the other program.
(
  cd "$out/duplicate2"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  sed 's/def chosen /def stale /' "$out/nested2/Selected.lean" >Stale.lean
  compile Stale
  sed -e '1i import Stale' -e 's/⟨chosen, quoteHandler/⟨stale, quoteHandler/' Recovered.lean >Mismatch.lean
  reject tree "user_example = Installed.encode plan.program" lean -j1 -EhasSorry Mismatch.lean
)

reject grammar "rejected action/blue" check nested2 nested2
(cd "$out/alias"; compile Project)
reject handler "rejected action/blue expected active handler" check alias alias --law
(cd "$out/reselected"; compile Project)
reject proof "rejected declaration activeLaw" check requested reselected --law
check reselected reselected --law
(
  cd "$out/reselected"
  cp "$d"/{Recovered,LawClient}.lean .
  export LEAN_PATH="$PWD:$LEAN_PATH"
  compile Selected; compile Installation; compile Recovered; compile LawClient
  sed 's/derive user_active user_activeLaw/derive user_active user_aliasLaw/' Recovered.lean >Swap.lean
  reject consumer "unexpected law application" lean -j1 -EhasSorry Swap.lean
)
BASH
