#!/usr/bin/env bash
# Run from repository root using fresh materialization and frontier outputs.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
o=$(realpath "$1")
r=$(realpath "$2")
mode=$3
t=$(mktemp -d)
echo "Joint $mode in $t"
case "$mode" in
  same|renamed|swapped|snoc) ;;
  *) exit 2 ;;
esac
ulimit -c 0
mkdir "$t"/{base,live,proof}
for side in base live;do
  here=$t/$side
  src=ref
  if [[ $side == live ]];then
    src=same
    if [[ $mode == renamed ]];then src=renamed;fi
  fi
  if [[ $side == live && $mode == snoc ]];then
    cp -rL "$r/same/Examples" "$here/Examples"
    sed -i '/^def snoc /s/\bx\b/word/g' "$here/Examples/WordLibrary.lean"
    grep -F 'def snoc (word : Word)' "$here/Examples/WordLibrary.lean"
  elif [[ $side == base && $mode == renamed ]];then
    mkdir "$here/Examples"
    find "$r/ref/Examples" -mindepth 1 -maxdepth 1 ! -name "WordLibrary.*" ! -name "ScopeLibrary.*" ! -name "ExpressionLibrary.*" -exec ln -s -t "$here/Examples" {} +
    cp "$r/renamed/Examples/"{WordLibrary,ScopeLibrary,ExpressionLibrary}.lean "$here/Examples/"
  else
    ln -s "$r/$src/Examples" "$here/Examples"
  fi
  cp "$r/$src/"{input.forms,Choice.lean} "$here/"
  if [[ $mode == swapped ]];then
    patch --batch "$here/input.forms" "$d/swapped.diff"
  fi
  cp "$here/input.forms" "$here/evidence.forms"
  python3 scripts/forms.py emit "$here/input.forms" >"$here/Project.lean"
done
cmp "$t/base/Project.lean" "$t/live/Project.lean"
cp "$r/ref/Base.lean" "$t/base/"
cp "$r/same/"{Live,Validation,Evidence,Selection,Receipt,Client}.lean "$t/live/"
cp "$t/live/input.forms" "$t/proof/"
cp "$d/"{Tree,Projection,Generate,BuildIndex,Links,Balanced,Proof,ClosedTable,Installed,Rows,Overlay,Hybrid,Link,Boundary,Checked}.lean "$t/proof/"
if [[ $mode == swapped ]];then
  cp "$d/Swap.lean" "$t/live/Receipt.lean"
  cp "$d/Swapped.lean" "$t/proof/Checked.lean"
fi
lake env bash -eu -s "$t" "$o" "$r" "$mode" <<'RUN'
t=$1
lib="$3/support:$2/ref:$LEAN_PATH"
compile() {
  for m in "$@";do
    echo "$PWD/$m"
    command time -f "%e %M" -o "$m.cost" timeout 100s lean -j1 -EhasSorry -M6144 -o "$m.olean" "./$m.lean" >"$m.log" 2>&1 ||
      { head -15 "$m.log" |cut -c1-175;exit 1; }
  done
}
for side in base live;do
  cd "$t/$side"
  export LEAN_PATH="$PWD:$lib"
  if [[ $side == base && $4 == renamed ]];then compile Examples/WordLibrary Examples/ScopeLibrary Examples/ExpressionLibrary;fi
  if [[ $side == live && $4 == snoc ]];then
    compile Examples/WordLibrary Examples/ScopeLibrary Examples/ExpressionLibrary
  fi
  compile Project
  if [[ $side == live ]];then
    cp "$t/base/Base.olean" .
    compile Choice Live
    if [[ $4 == snoc ]];then
      sed -i 's/theorem accepted/theorem rejected/;s/Live.entries = none/Live.entries ≠ none/' Validation.lean
      compile Validation
      exit 0
    fi
    compile Validation Evidence Selection
    if [[ $4 != swapped ]];then compile Client;fi
    compile Receipt
  else
    compile Base
  fi
done
cd "$t/proof"
export LEAN_PATH="$PWD:$lib"
compile Tree Projection Generate BuildIndex Links Boundary Overlay
export LEAN_PATH="$PWD:$t/base:$lib"
compile Balanced
export LEAN_PATH="$PWD:$lib"
compile Proof ClosedTable
export LEAN_PATH="$PWD:$t/live:$lib"
compile Installed Rows Hybrid Link Checked
RUN
