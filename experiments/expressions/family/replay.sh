#!/usr/bin/env bash
# Compile the support once and keep each generated project separate.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
words=$d/../scope/words.forms
after=$d/../scope/challenge/after.forms
out=$(mktemp -d)
echo "Evidence in $out"
bash "$d/check.sh" "$words" "$out/original"

# Recombine the two grammatically compatible halves without carrying
# over the old answers or the proofs specific to the previous action.
combine() {
  sed '/^(def Combine /,$d' "$1"
  sed -n '/^(def Combine /,/^(def direct /p' "$2"
  sed -n '/^(def Result /,/^(prove verified /{ /^(prove verified /!p; }' "$1"
}
cp "$after" "$out/forward.forms"
combine "$words" "$after" >"$out/repeat.forms"
combine "$after" "$words" >"$out/single.forms"
combine "$after" "$after" | sed 's/(f r (p rhs (newSlot A r)))/(f (p rhs (newSlot A r)) r)/' \
  >"$out/reversed.forms"
sed '/^(def outer /s/\bt\b/subtree/g' "$words" >"$out/alpha.forms"

# Under the first action the inserted local is invisible even on open
# code. The altered definition must fail the interface comparison.
sed '/^(def outer /d
/^(def Term /i (def outer ((V Small) (e (Expr V))) (Expr (More V)) (local (More V) (beneath language V one e) (here (More V))))
' "$words" >"$out/hidden.forms"
sed 's/(p rhs (newSlot A (p lhs (ignore A a))))/a/' "$out/single.forms" >"$out/filler.forms"
cp "$out/single.forms" "$out/stale.forms"
for n in forward repeat single reversed alpha hidden filler stale; do
  mkdir "$out/$n"
  python3 scripts/forms.py emit "$out/$n.forms" >"$out/$n/Project.lean"
  cp "$d"/{Client,Installation}.lean "$out/$n/"
done
cp "$words" "$out/stale.forms"

lake env bash -eu -s "$out" "$d" <<'BASH'
out=$1
cd "$out/original/support"
export LEAN_PATH="$PWD:$LEAN_PATH"
compile() {
  lean -EhasSorry -j1 -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { grep -m 3 -A 8 error: "$1.log" || tail -20 "$1.log"; exit 1; }
}
trial() {
  local dir=$out/$1 log=$out/$1.log
  (cd "$dir"; compile Project)
  if lean -EhasSorry -j1 --run Check.lean "$dir.forms" "$dir" >"$log" 2>&1; then
    cat "$log"
    test "$#" = 1
    (cd "$dir"; export LEAN_PATH="$PWD:$LEAN_PATH"; compile Selected; compile Installation; compile Client)
  else
    cat "$log"
    test "$#" = 2
    grep -Fq "rejected $2" "$log"
  fi
}
for n in forward repeat single reversed alpha; do trial "$n"; done
cmp "$out/alpha/Selected.lean" "$out/original/live/Selected.lean"
trial hidden "interface AuthorText.user_outer"
trial filler "action/blue expected seed"
trial stale "declaration rhsOfU"

cd "$out/reversed"
export LEAN_PATH="$PWD:$LEAN_PATH"
sed 's/def selected /def forward /' "$out/forward/Selected.lean" >Forward.lean
cp "$2/Controls.lean" .
compile Forward
compile Controls
BASH
