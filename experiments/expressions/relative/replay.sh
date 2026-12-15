#!/usr/bin/env bash
# Run from the repository root on trusted sources.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
old=$d/../capability
out=$(mktemp -d)
echo "Evidence in $out"
mkdir "$out/support" "$out/project"
cp "$d/../correspondence"/{Source,Reader}.lean "$old/Check.lean" "$out/support/"
cp "$old"/{Arity,Bridge,Lower}.lean "$d"/{Install,Normalize,Compare}.lean "$out/project/"
cat "$old/author.forms" "$d/laws.forms" >"$out/request.forms"
lake build Examples.ExpressionLibrary \
  SquareKit.Internal.GraphArtifactEquality SquareKit.FirstOrderRelative \
  Examples.RepresentativeSelection Examples.FinitePower \
  >"$out/build.log" 2>&1 || { tail -18 "$out/build.log"; exit 1; }
python3 scripts/forms.py emit "$out/request.forms" >"$out/project/Project.lean"
python3 scripts/forms.py replay "$out/request.forms" "$out/project/Project.lean" --explicit \
  >"$out/ordinary.log" 2>&1 || { tail -10 "$out/ordinary.log"; exit 1; }
sed 's/(tagAt A d b (long A f e s))/(tagAt A d b (short A f s))/' "$out/request.forms" >"$out/replaced.forms"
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
if lean -j1 -EhasSorry --run Check.lean "$out/project" "$out/replaced.forms" \
    >"$out/negative.log" 2>&1; then
  echo "accepted different request"
  exit 1
fi
grep -F 'rejected declaration request' "$out/negative.log"
cd "$out/project"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Arity Bridge Lower Install Normalize Compare; do compile "$m"; done
cat Normalize.log Compare.log
grep -F '[true, false, false, false, true]' Normalize.log
grep -F '[false, false, false, true, true]' Normalize.log
RUN
