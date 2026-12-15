#!/usr/bin/env bash
# From the repository root. Supply a fresh #1024 evidence directory.
set -euo pipefail
o=$(realpath "${1:?pass the materialize replay directory}")
d=$(realpath "$(dirname "$0")")
r=$(mktemp -d)
echo "Evidence in $r"
test -f "$o/main/Receipt.olean"
cmp experiments/expressions/scope/words.forms "$o/main/input.forms"
lake build SquareKit.Internal.GraphEmission >"$r/build.log" 2>&1 || { tail -12 "$r/build.log";exit 1; }
mkdir "$r/support"
cp "$d"/{Load,Frontier,Explain}.lean "$r/support"
for n in ref same changed renamed hint; do
  mkdir -p "$r/$n/Examples"
  find "$PWD/.lake/build/lib/lean/Examples" -mindepth 1 -maxdepth 1 \
    ! -name 'WordLibrary.*' ! -name 'ScopeLibrary.*' ! -name 'ExpressionLibrary.*' \
    -exec ln -s -t "$r/$n/Examples" {} +
  cp Examples/{ScopeLibrary,ExpressionLibrary}.lean "$r/$n/Examples/"
  arg=w
  body=w
  case "$n" in
    changed) body='[]';;
    renamed) arg=v; body=v;;
    hint) body='id w';;
  esac
  sed "/^def pushTail /i def payload ($arg : Word) : Word := $body\ndef innerTail (w : Word) := payload w\ndef outerTail (w : Word) := innerTail w
    /^def pushTail /s/(w,())/(outerTail w,())/" Examples/WordLibrary.lean >"$r/$n/Examples/WordLibrary.lean"
  cp "$o/main/"{Project.lean,Choice.lean,Client.lean,Evidence.lean,Selection.lean,Validation.lean,Receipt.lean,input.forms,evidence.forms} "$r/$n/"
  if [[ $n == ref ]]; then
    { echo 'import Load'; cat "$o/ref/Base.lean"; echo '#slice Before'; } >"$r/$n/Base.lean"
  else
    { echo 'import Load'; cat "$o/main/Live.lean"; echo '#slice After'; } >"$r/$n/Live.lean"
    cp "$d"/{Call,Compare,Accept,Reject,Reuse}.lean "$r/$n/"
  fi
done
# An import independent of the measured graph.
echo 'def unusedExample : Nat := 17' >"$r/same/Unused.lean"
sed -i '1i import Unused' "$r/same/Project.lean"
mkdir "$r/same/"{normal,alternate}
cp "$d/Runtime.lean" "$r/same/normal/Runtime.lean"
sed '/^def supply /i @[implemented_by executionProvider]' "$d/Runtime.lean" >"$r/same/alternate/Runtime.lean"
cat >>"$r/changed/Reject.lean" <<'EOF'

open Display in
theorem lost : request pushTail [true,true] ≠ expected [true,true] := by
  intro e
  cases (criterion ..).mp e
EOF
cat >>"$r/renamed/Reject.lean" <<'EOF'

open Display in
theorem retained (w : Word) : request pushTail w = expected w := (criterion ..).mpr rfl
EOF
sed -i 's/= none :=/= some "pushTail" :=/' "$r/hint/Validation.lean"
cp "$d/Hint.lean" "$r/hint/"
lake env bash -eu -s "$o" "$r" <<'RUN'
o=$1;r=$2
compile() {
  echo "$n $1"
  time lean -j1 -EhasSorry -Dprofiler=true -Dprofiler.threshold=0 -o "$1.olean" "./$1.lean" \
    >"$1.log" 2>&1 || { grep -m 3 -A 6 error: "$1.log" || tail -12 "$1.log";exit 1; }
}
export LEAN_PATH="$r/support:$o/ref:$LEAN_PATH"
(n=support;cd "$r/support";for m in Frontier Explain Load;do compile "$m";done)
for n in ref same changed renamed hint; do
  (
    cd "$r/$n"
    export LEAN_PATH="$PWD:$r/ref:$LEAN_PATH"
    compile Examples/WordLibrary
    compile Examples/ScopeLibrary
    compile Examples/ExpressionLibrary
    if [[ $n == ref ]]; then compile Base;exit 0;fi
    if [[ $n == same ]];then compile Unused;fi
    for m in Project Choice Client Live Validation;do compile "$m";done
    if [[ $n == hint ]];then compile Hint;exit 0;fi
    for m in Evidence Selection Receipt Call Compare;do compile "$m";done
    if [[ $n == same ]];then
      compile Accept
      compile Reuse
      for m in normal alternate;do
        (cd "$m";lean -j1 -EhasSorry -o Runtime.olean Runtime.lean) >"$m.out" 2>&1 || { tail -10 "$m.out";exit 1; }
        head -n -1 "$m.out" >"$m.records"
      done
      cmp normal.records alternate.records
      grep -F '([false, true, false, false, true], [true, true], PUnit.unit)' normal.out
      grep -F '([false, true, false, false, true], [], PUnit.unit)' alternate.out
    else compile Reject;fi
  )
done
RUN
