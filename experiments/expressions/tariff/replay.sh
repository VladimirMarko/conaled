#!/usr/bin/env bash
# From the repository root. Each author choice gets a separate Project.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
family=$here/../family
sharing=$here/../sharing
law=$here/../law
out=$(mktemp -d)
echo "Evidence in $out"

bash "$family/check.sh" "$family/trial.forms" "$out/base" >"$out/base.log" 2>&1 ||
  { tail -15 "$out/base.log"; exit 1; }
support=$out/base/support
lake build Applications.Resources.FirstOrderSharing SquareKit.FirstOrderRestriction \
  Applications.Stack.PrimitiveCalls Applications.Stack.Retain Applications.Stack.AssemblyCost \
  SquareKit.FirstOrderComparison >"$out/build.log" 2>&1 || { tail -15 "$out/build.log"; exit 1; }
cp "$sharing"/{Emit,Price,Bounds,Controls}.lean "$law"/{Separation,Repeated}.lean "$support/"

for i in fork mixed; do
  { sed '/^(def Times /,$d' "$law/author.forms"
    cat "$here/$i.forms"
    sed -n '/^(def active /,$p' "$law/author.forms"
  } >"$out/$i.forms"
done
sed '/^(prove activeLaw /i (prove aliasLaw () (Natural active) (reason H Natural certified))' \
  "$out/fork.forms" >"$out/requested.forms"
sed '/^(prove activeLaw /s/(reason H Natural certified)/aliasLaw/' \
  "$out/requested.forms" >"$out/reselected.forms"

for name in fork mixed reselected; do
  dir=$out/$name
  mkdir "$dir"
  python3 scripts/forms.py emit "$dir.forms" >"$dir/Project.lean"
  cp "$family/Installation.lean" "$law"/{Recovered,LawClient}.lean "$sharing/OrdinaryCore.lean" "$dir/"
done
cp "$here"/*.lean "$out/fork"

lake env bash -eu -s "$out" "$support" <<'RUN'
out=$1
support=$2
export LEAN_PATH="$support:$LEAN_PATH"
compile() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { grep -m 3 -A 8 'error' "$1.log" || tail -16 "$1.log"; exit 1; }
}
reject() {
  local log=$1.log pattern=$2
  shift 2
  if "$@" >"$log" 2>&1; then echo "unexpected acceptance $log"; exit 1; fi
  grep -F "$pattern" "$log" || { tail -12 "$log"; exit 1; }
}
check() {
  lean -j1 -EhasSorry --run "$support/Check.lean" "$out/$1.forms" "$PWD" --law
}
cd "$support"
for mod in Separation Repeated Emit Price Bounds Controls; do compile "$mod"; done
for name in fork mixed reselected; do (
  cd "$out/$name"
  compile Project
  if [[ $name == reselected ]]; then reject proof 'rejected declaration activeLaw' check requested; fi
  check "$name"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for mod in Selected Installation Recovered LawClient OrdinaryCore; do compile "$mod"; done
  case $name in
    fork)
      for mod in Fork Tariff Demand Prepare Trial Client; do compile "$mod"; done
      cat Trial.log Client.log
      sed -e 's/def chosen /def stale /' -e 's/def stale :.*$/def stale : ScopedFamily.Tree 0 := .input true/' Selected.lean >Stale.lean
      compile Stale
      sed -e '1i import Stale' -e 's/⟨chosen, quoteHandler/⟨stale, quoteHandler/' Recovered.lean >Mismatch.lean
      reject tree 'user_example = Installed.encode plan.program' lean -j1 -EhasSorry Mismatch.lean
      ;;
    mixed)
      sed '/^abbrev Ops/,$d' "$out/fork/Fork.lean" >Shape.lean
      echo 'end Fork' >>Shape.lean
      reject shape 'SuppliedLaw.plan.action = Recipe.seed.body.pair' lean -j1 -EhasSorry Shape.lean
      ;;
    reselected)
      sed 's/derive user_active user_activeLaw/derive user_active user_aliasLaw/' Recovered.lean >Swap.lean
      reject consumer 'unexpected law application' lean -j1 -EhasSorry Swap.lean
      ;;
  esac
); done
RUN
