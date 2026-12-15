#!/usr/bin/env bash
# Run from the repository root. Keep generated projects out of the source tree.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
mkdir "$out/support" "$out/project"
cp "$d/../correspondence"/{Source,Reader}.lean "$d/Check.lean" "$out/support"
cp "$d"/{Arity,Point,Bridge,Lower,Legacy,Evidence,Client,Context,Blue,Frames}.lean "$out/project"
cp "$d/author.forms" "$out"
lake build Examples.ExpressionLibrary \
  SquareKit.Internal.GraphArtifactEquality Applications.Stack.Representation SquareKit.FirstOrderRepresentation \
  Examples.FirstOrderRepresentation >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
python3 scripts/forms.py emit "$out/author.forms" >"$out/project/Project.lean"
python3 scripts/forms.py replay "$out/author.forms" "$out/project/Project.lean" --explicit \
  >"$out/ordinary.log" 2>&1 || { tail -10 "$out/ordinary.log"; exit 1; }
sed 's/(activeLaw BinaryCode/(aliasLaw BinaryCode/' "$out/author.forms" >"$out/alias.forms"
sed 's/accept user_I user_zero user_active user_activeLaw/accept user_I user_zero user_active user_aliasLaw/' \
  "$out/project/Evidence.lean" >"$out/project/Wrong.lean"

lake env bash -eu -s "$out" <<'BASH'
out=$1
cd "$out/support"
export LEAN_PATH="$PWD:$LEAN_PATH"
compile() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { grep -m 3 -A 6 error: "$1.log" || tail -16 "$1.log"; exit 1; }
}
reject() {
  local log=$out/$1.log pattern=$2
  shift 2
  if "$@" >"$log" 2>&1; then echo "unexpected acceptance $log"; exit 1; fi
  grep -F "$pattern" "$log" || { tail -12 "$log"; exit 1; }
}
for m in Source Reader Check; do compile "$m"; done
(cd "$out/project"; compile Project)
lean -j1 -EhasSorry --run Check.lean "$out/project" "$out/author.forms"
reject source 'rejected declaration localLaw' lean -j1 -EhasSorry --run Check.lean \
  "$out/project" "$out/alias.forms"
cd "$out/project"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Arity Point Bridge Lower Legacy Evidence Client Context Blue Frames; do
  compile "$m"
done
reject host 'unexpected law application' lean -j1 -EhasSorry Wrong.lean
BASH
