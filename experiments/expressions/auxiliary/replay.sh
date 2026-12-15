#!/usr/bin/env bash
# Run in a trusted checkout from the repository root.
set -euo pipefail
out=$(mktemp -d)
echo "Evidence in $out"
d=experiments/expressions
for name in inline reverse named crossed original;do mkdir "$out/$name";done
cat "$d/semigroups/"{laws,clients,variation}.forms >"$out/reverse/input.forms"
sed -e 's/(handle steps) (law steps)/(handle (leafOf Letter red)) (law (leafOf Letter red))/' \
    -e 's/(local Letter (cat Letter xref yref) (local (More Letter) rhsOfU finish))/(local Letter xref (cat (More Letter) t t))/' \
    "$d/law/author.forms" >"$out/inline/input.forms"
sed '/^(def certified/i(prove named () (Natural (handle (leafOf Letter red))) (law (leafOf Letter red)))
/^(def certified/s/(law (leafOf Letter red))/named/' "$out/inline/input.forms" >"$out/named/input.forms"
sed '/^(def certified/i(prove other ((n Times)) (Natural (handle n)) (law n))' "$out/inline/input.forms" >"$out/original/input.forms"
sed '/^(def certified/s/(law (leafOf Letter red))/(other (leafOf Letter red))/' "$out/original/input.forms" >"$out/crossed/input.forms"
for path in "$out"/*;do
  python3 scripts/forms.py emit "$path/input.forms" >"$path/Project.lean"
done
# This sixth project deliberately bypasses the emitter.
mkdir "$out/manual"
sed 's/user_named/user_certified._proof_1/g' "$out/named/Project.lean" >"$out/manual/Project.lean"
lib=$d/auxiliary
mkdir "$out/support"
cp "$d/correspondence/"{Source,Reader}.lean "$d/materialize/Capture.lean" \
  "$lib/"{Expand,Match,ReadOne,Controls,Pick}.lean "$out/support/"
for n in inline reverse named crossed original manual; do
  path="$out/$n"
  source=$n
  case $n in
    crossed) source=original ;;
    manual) source=inline ;;
  esac
  cp "$out/$source/input.forms" "$path/source.forms"
  split -a1 -b4600 "$path/source.forms" "$path/source."
  touch "$path/source.c"
  cat "$path/source."{a,b,c} | cmp - "$path/source.forms"
  cp "$lib/Run.lean" "$path/"
  root=AuthorText.user_certified pathCode=x site=.arg
  direct=false expanded=true
  case $n in
    reverse) root=AuthorText.user_reverseWord pathCode=bfx site=.body,.fn,.arg ;;
    named) direct=true expanded=false ;;
    crossed) expanded=false ;;
  esac
  cat >"$path/Selection.lean" <<LEAN
import Project
import Pick

#pick $root "$pathCode" "source.forms"
def root := \`$root
def site : List Auxiliary.Side := [$site]
def expectDirect := $direct
def expectExpanded := $expanded
LEAN
done
lake build Examples.ExpressionLibrary Examples.CharacterSource SquareKit.Internal.GraphArtifactEquality \
  >"$out/build.log" 2>&1 || { tail -20 "$out/build.log"; exit 1; }
lake env bash -eu -s "$out" <<'RUN'
out=$1
base=$LEAN_PATH
compile() {
  lean -EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0 -o "$1.olean" "./$1.lean" \
    >"$1.log" 2>&1 || { grep -m 3 -A 8 error: "$1.log" || tail -10 "$1.log"; exit 1; }
}
cd "$out/support"
export LEAN_PATH="$PWD:$base"
for m in Source Reader Capture Expand Match ReadOne Controls Pick;do echo "$m";time compile "$m";done
for n in inline reverse named original crossed manual; do
  cd "$out/$n"
  export LEAN_PATH="$PWD:$out/support:$base"
  echo "$n"
  time compile Project
  time compile Selection
  grep -E ' uses AuthorText| expansion\(s\) accepted=' Selection.log
  time compile Run
  grep -F "'verdicts' depends on axioms" Run.log
  wc -c *.olean
done
RUN
cmp "$out/inline/records" "$out/manual/records"
grep -F 'expected AuthorText.user_law, recovered AuthorText.user_other' "$out/crossed/Selection.log"
