#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
old=$d/../capability
out=$(mktemp -d)
echo "Evidence in $out"
mkdir "$out/support" "$out/project"
cp "$d/../correspondence"/{Source,Reader}.lean "$old/Check.lean" "$out/support/"
cp "$old"/{Arity,Bridge,Lower}.lean "$d/../relative"/{Install,Normalize}.lean "$d"/{Transfer,Derive,Choice}.lean "$out/project/"
cat "$old/author.forms" "$d/../relative/laws.forms" "$d/lib.forms" >"$out/request.forms"
lake build Examples.ExpressionLibrary \
  SquareKit.Internal.GraphArtifactEquality SquareKit.FirstOrderRepresentation >"$out/build.log" 2>&1 || { tail -18 "$out/build.log"; exit 1; }
python3 scripts/forms.py emit "$out/request.forms" >"$out/project/Project.lean"
python3 scripts/forms.py replay "$out/request.forms" "$out/project/Project.lean" --explicit \
  >"$out/ordinary.log" 2>&1 || { tail -10 "$out/ordinary.log"; exit 1; }
python3 scripts/forms.py check "$d/levels.forms" --explicit >"$out/levels.log" 2>&1
if python3 scripts/forms.py check "$d/large.forms" >"$out/large.log" 2>&1; then
  echo "accepted a small family at the larger level"
  exit 1
fi
grep -F 'error: Type mismatch' "$out/large.log"
grep -F 'of sort `Type 2`' "$out/large.log"
mkdir "$out/general" "$out/inline"
sed 's/(leftLift A f d) (rightLift/(fn ((x (PlusOne A))) (same (PlusOne A) x)) (rightLift/' \
  "$out/request.forms" >"$out/inline.forms"
python3 scripts/forms.py emit "$out/inline.forms" >"$out/inline/Project.lean"
python3 scripts/forms.py emit "$d/levels.forms" >"$out/general/Project.lean"
lake env bash -eu -s "$out" "$d" <<'RUN'
out=$1
d=$2
cd "$out/support"
export LEAN_PATH="$PWD:$LEAN_PATH"
compile() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { grep -m 3 -A 6 error: "$1.log" || tail -16 "$1.log"; exit 1; }
}
for m in Source Reader Check; do compile "$m"; done
(cd "$out/general"; compile Project)
if lean -j1 -EhasSorry --run Check.lean "$out/general" "$d/levels.forms" >"$out/generic.log" 2>&1; then
  echo "unexpected coverage of universe inference"
  exit 1
fi
grep -F 'rejected declaration atSmall' "$out/generic.log"
(cd "$out/inline"; compile Project)
if lean -j1 -EhasSorry --run Check.lean "$out/inline" "$out/inline.forms" >"$out/inline.log" 2>&1; then
  echo "unexpected coverage of the inline proof"
  exit 1
fi
grep -F 'rejected declaration derive' "$out/inline.log"
(cd "$out/project"; compile Project)
lean -j1 -EhasSorry --run Check.lean "$out/project" "$out/request.forms"
cd "$out/project"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Arity Bridge Lower Install Normalize Transfer Derive Choice; do compile "$m"; done
sed 's/user_lawThree/natural_requestTri/' Transfer.lean >Wrong.lean
sed 's/def picked := selected user_threeC/def picked := tri/' Transfer.lean >Other.lean
reject() {
  compile "$1"
  sed "s/import Transfer/import $1/" Derive.lean >"${1}Derive.lean"
  compile "${1}Derive"
  sed "s/import Derive/import ${1}Derive/" Choice.lean >"${1}Check.lean"
  if lean -j1 -EhasSorry "${1}Check.lean" >"$1.err" 2>&1; then
    echo "accepted a different selection in $1"
    exit 1
  fi
  grep -F "unexpected selection Capability.$2" "$1.err"
}
reject Wrong by_author
reject Other picked
RUN
