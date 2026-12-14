#!/usr/bin/env bash
# Take a fresh successful replay directory. Use isolated subdirectories
# for every changed project, since all have the same module names.
set -euo pipefail
out=$(realpath "${1:?pass the output directory of replay.sh}")
test -f "$out/main/Receipt.olean"
t=$out/controls
mkdir "$t"
src=$out/main/input.forms
sed '/^  (bitcases /s/(same Word x)/(chain Word x x x (same Word x) (same Word x))/' \
  "$src" >"$t/adjacent.forms"
sed -e 's/u (outer (More Letter) t)/u u/' \
    -e '/^(def answer /s/ (appendWord x y)))$/ (appendWord (appendWord x y) x)))/' \
    "$src" >"$t/slot.forms"
{ printf ' \t\r\n'; cat "$src"; } >"$t/spaces.forms"
for n in adjacent slot spaces library crossed hidden reference; do
  mkdir "$t/$n"
  cp "$out/main/"*.lean "$t/$n/"
  cp "$src" "$t/$n/input.forms"
done
for n in adjacent slot spaces; do
  python3 scripts/forms.py emit "$t/$n.forms" >"$t/$n/Project.lean"
done
cp "$t/adjacent/Project.lean" "$t/crossed/"
cp "$t/adjacent.forms" "$t/adjacent/input.forms"
cp "$t/spaces.forms" "$t/spaces/input.forms"
for dir in "$t"/*/; do cp "$dir/input.forms" "$dir/evidence.forms"; done

# Overlay a single library module, keeping the reference capture separate.
overlay() {
  mkdir "$t/$1/Examples"
  find "$PWD/.lake/build/lib/lean/Examples" -mindepth 1 -maxdepth 1 ! -name "$2.*" \
    -exec ln -s -t "$t/$1/Examples" {} +
}
overlay library ExpressionLibrary
sed 's/def nilIndex : Number := 0/def nilIndex : Number := id 0/' \
  Examples/ExpressionLibrary.lean >"$t/library/Examples/ExpressionLibrary.lean"

for n in hidden reference; do
  overlay "$n" WordLibrary
  body=w
  if [[ $n == hidden ]]; then body='[]'; fi
  sed "/^def pushTail /i def hiddenTail (w : Word) : Word := $body
    /^def pushTail /s/(w,())/(hiddenTail w,())/" \
    Examples/WordLibrary.lean >"$t/$n/Examples/WordLibrary.lean"
done
cp "$out/ref/Base.lean" "$t/reference/"
for pair in reference/Base hidden/Live; do
  cat >>"$t/$pair.lean" <<LEAN

open Lean Elab Command in
run_cmd do
  let val ← ofExcept (recordExpr (← getConstInfo \`SquareKit.Author.hiddenTail))
  install \`${pair#*/}.helper (mkConst \`\`ConstantInfo) val
LEAN
done
cat >>"$t/hidden/Receipt.lean" <<'LEAN'

example : pinned Base.SquareKit.Author.pushTail Live.SquareKit.Author.pushTail = true := by
  decide +kernel
example : pinned Base.helper Live.helper = false := by decide +kernel
example : SquareKit.Author.pushTail [true,true] = ([],()) := rfl
LEAN

lake env bash -eu -s "$out" <<'RUN'
out=$1
t=$out/controls
export LEAN_PATH="$out/ref:$LEAN_PATH"
compile() {
  lean -j1 -EhasSorry -o "$1.olean" "./$1.lean" >"$1.log" 2>&1 ||
    { grep -m 2 -A6 error: "$1.log" || tail -10 "$1.log"; exit 1; }
}
# An earlier reading cannot attest new bytes even if they parse identically.
(
  cd "$t/spaces"
  export LEAN_PATH="$out/main:$LEAN_PATH"
  if lean -j1 -EhasSorry ./Evidence.lean >stale.log 2>&1; then exit 1; fi
  grep -F "string literal does not match" stale.log
)
for pair in slot/finish crossed/reads library/nilIndex; do
  (
    cd "$t/${pair%/*}"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    if [[ -d Examples ]]; then compile Examples/ExpressionLibrary; fi
    compile Project
    compile Live
    sed "s/= none :=/= some \"${pair#*/}\" :=/" Validation.lean >Reject.lean
    compile Reject
    echo "First difference at ${pair#*/}"
  )
done
(
  cd "$t/reference"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  compile Examples/WordLibrary
  compile Base
  echo 'import Base
example : SquareKit.Author.pushTail [true,true] = ([true,true],()) := rfl' >Display.lean
  compile Display
)
for n in adjacent spaces hidden; do
  (
    cd "$t/$n"
    if [[ $n == hidden ]]; then
      export LEAN_PATH="$PWD:$t/reference:$LEAN_PATH"
      compile Examples/WordLibrary
    else
      export LEAN_PATH="$PWD:$LEAN_PATH"
    fi
    for mod in Project Choice Client Live Evidence Validation Selection Receipt; do compile "$mod"; done
    echo "Accepted $n"
  )
done
RUN
