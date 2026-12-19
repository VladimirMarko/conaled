#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
old=$d/../capability
out=$(mktemp -d)
echo "Evidence in $out"
mkdir "$out/support" "$out/project"
cp "$d/../correspondence"/{Source,Reader}.lean "$old/Check.lean" "$out/support/"
cp "$old"/{Arity,Bridge,Lower}.lean "$d/../relative"/{Install,Normalize}.lean \
  "$d/../rules"/{Transfer,Derive}.lean "$d"/{Extension,Swap,TurnClass,Reverse,Combined}.lean "$out/project/"
cat "$old/author.forms" "$d/../relative/laws.forms" "$d/../rules/lib.forms" \
  "$d"/{square,turn,lift,client,both}.forms >"$out/request.forms"
lake build Examples.ExpressionLibrary Applications.Stack.PrimitiveCalls \
  SquareKit.FirstOrderRepresentation SquareKit.FirstOrderRelative \
  SquareKit.Internal.GraphArtifactEquality >"$out/build.log" 2>&1 || { tail -18 "$out/build.log"; exit 1; }
python3 scripts/forms.py emit "$out/request.forms" >"$out/project/Project.lean"
python3 scripts/forms.py replay "$out/request.forms" "$out/project/Project.lean" --explicit \
  >"$out/ordinary.log" 2>&1 || { tail -10 "$out/ordinary.log"; exit 1; }
lake env bash -eu -s "$out" <<'RUN'
out=$1
cd "$out/support"
export LEAN_PATH="$PWD:$LEAN_PATH"
compile() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { grep -m 3 -A 6 error: "$1.log" || tail -16 "$1.log"; exit 1; }
}
for m in Source Reader Check; do compile "$m"; done
(cd "$out/project"; compile Project)
lean -j1 -EhasSorry --run Check.lean "$out/project" "$out/request.forms"
cd "$out/project"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Arity Bridge Lower Install Normalize Transfer Derive Extension Swap TurnClass Reverse Combined; do
  compile "$m"
done
RUN
