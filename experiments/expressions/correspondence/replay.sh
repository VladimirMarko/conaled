#!/usr/bin/env bash
set -euo pipefail
d=$(dirname "$0")
scope=$d/../scope
out=$(mktemp -d)
echo "Evidence in $out"
bash "$d/check.sh" "$scope/words.forms" "$out/once" >"$out/once.log" 2>&1 || { tail -15 "$out/once.log"; exit 1; }
grep -Fx 'accepted 53 declarations, once' "$out/once.log"
bash "$d/check.sh" "$scope/challenge/after.forms" "$out/twice" >"$out/twice.log" 2>&1 ||
  { tail -15 "$out/twice.log"; exit 1; }
grep -Fx 'accepted 61 declarations, twice' "$out/twice.log"

# Run the checker on fresh well-typed modules. Prebuilt support stays
# outside the tested import path, including for the changed library.
words=$out/once/input.forms
project=$out/once/live/Project.lean
trial() {
  local name=$1 src=$2 expected=$3
  local dir=$out/$name
  lake env bash -eu -c '
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    if test -f Examples/ExpressionLibrary.lean; then
      lean -j1 -EhasSorry -o Examples/ExpressionLibrary.olean Examples/ExpressionLibrary.lean >import.log
    fi
    lean -j1 -EhasSorry -o Project.olean Project.lean >compile.log
  ' _ "$dir"
  local result=0
  lake env bash -eu -c '
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -j1 -EhasSorry --run Check.lean "$2" "$3"
  ' _ "$out/once/support" "$src" "$dir" >"$dir/check.log" 2>&1 || result=$?
  if [[ $expected == accept ]]; then
    test "$result" = 0
    grep -Fx 'accepted 53 declarations, once' "$dir/check.log"
  else
    test "$result" != 0
    grep -F "rejected $expected" "$dir/check.log"
  fi
}

# The proof choice changes while the proposition and execution survive.
mkdir "$out/proof"
sed '/^  (bitcases /s/(same Word x)/(chain Word x x x (same Word x) (same Word x))/' "$words" >"$out/proof.forms"
python3 scripts/forms.py emit "$out/proof.forms" >"$out/proof/Project.lean"
trial proof "$words" 'declaration reads'
mkdir "$out/chosen"
cp "$out/proof/Project.lean" "$out/chosen/"
trial chosen "$out/proof.forms" accept

# Redirect the older slot and its expected result together.
mkdir "$out/slot"
sed -e 's/u (outer (More Letter) t)/u u/' \
    -e '/^(def answer /s/ (appendWord x y)))$/ (appendWord (appendWord x y) x)))/' \
    "$words" >"$out/slot.forms"
python3 scripts/forms.py emit "$out/slot.forms" >"$out/slot/Project.lean"
trial slot "$words" 'declaration finish'

# Keep sourceHex fixed and redirect both program and answer.
mkdir "$out/redirect"
sed -e '/^  /s/user_xref/user_yref/g' -e '/^def user_answer /{n;s/user_x/user_y/g;}' \
  "$project" >"$out/redirect/Project.lean"
trial redirect "$words" 'declaration rhsOfU'

# Change the imported definition behind the same name and type.
mkdir -p "$out/library/Examples"
find "$PWD/.lake/build/lib/lean/Examples" -mindepth 1 -maxdepth 1 ! -name "ExpressionLibrary.*" -exec ln -s -t "$out/library/Examples" {} +
sed 's/def nilIndex : Number := 0/def nilIndex : Number := id 0/' \
  Examples/ExpressionLibrary.lean >"$out/library/Examples/ExpressionLibrary.lean"
cp "$project" "$out/library/"
trial library "$words" 'declaration nilIndex'

# New file bytes, same references. The old marker remains in Project.
mkdir "$out/spaces"
cp "$project" "$out/spaces/"
printf ' \t\r\n' >"$out/spaces.forms"
cat "$words" >>"$out/spaces.forms"
trial spaces "$out/spaces.forms" accept

# Resolution alone cannot identify the semantics. Even with the original
# types and proofs intact the client must reject the other source plan.
mkdir "$out/wrong-plan"
cp "$out/once/live/"{Project.olean,Client.lean} "$out/wrong-plan/"
cp "$out/twice/live/Choice.lean" "$out/wrong-plan/"
lake env bash -eu -c '
  cd "$1/wrong-plan"
  export LEAN_PATH="$PWD:$1/once/support:$LEAN_PATH"
  lean -j1 -EhasSorry -o Choice.olean Choice.lean
  if lean -j1 -EhasSorry Client.lean >plan.log 2>&1; then exit 1; fi
  grep -F "AuthorText.user_lower AuthorText.user_example" plan.log
  grep -E "code (_root_\.)?selected" plan.log
' _ "$out"

# Change run and its callers together. A helper in the client's
# namespace retains the old behavior but cannot validate the new plan.
mkdir "$out/shadow"
sed -e '/^  (binaryRun /s/(lower e) x y z)/(lower e) y x z)/' \
    -e 's/(run e k x y z)/(run e k y x z)/g' \
    -e 's/(run example k x y z)/(run example k y x z)/g' \
    "$words" >"$out/shadow.forms"
python3 scripts/forms.py emit "$out/shadow.forms" >"$out/shadow/Project.lean"
cat >>"$out/shadow/Project.lean" <<'LEAN'

def Correspondence.user_run (e : AuthorText.user_Term) (s : SquareKit.Author.Tail)
    (x y : SquareKit.Author.Word) (z : SquareKit.Author.StackOf s) :=
  SquareKit.Author.binaryRun SquareKit.Author.Word SquareKit.Author.appendWord s
    (AuthorText.user_lower e) x y z
LEAN
trial shadow "$out/shadow.forms" 'unsupported program or action'

# A spurious helper must also leave the correct project usable.
cp "$project" "$out/extra.lean"
echo 'def Correspondence.user_run := false' >>"$out/extra.lean"
bash "$d/check.sh" "$words" "$out/extra" "$out/extra.lean" >"$out/extra.log" 2>&1
grep -Fx 'accepted 53 declarations, once' "$out/extra.log"
