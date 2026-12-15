#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
bash "$d/manual.sh" "$out/base"
lake build Examples.ExpressionLibrary Examples.ProjectEntry Examples.ProbabilityCorrelation \
  Applications.Resources.FirstOrderSharing >"$out/build.log" 2>&1 ||
  { tail -18 "$out/build.log"; exit 1; }
lake env bash -eu -s "$out" "$d" <<'RUN'
out=$1
d=$2
export LEAN_PATH="$out/base:$LEAN_PATH"
cli() {
  local mode=$1
  shift
  python3 scripts/forms-project.py "$mode" "$d/Draw.forms" "$@"
}
cli emit "$out/translation"
cli replay "$out/translation" >"$out/checked"
for e in shared twice skip nested; do
  cli inspect "$d/$e.expected"
  cli run "$e" - 1 01 >"$out/$e.author"
  lean -j1 -EhasSorry --run "$out/base/Manual.lean" "$e" - 1 01 >"$out/$e.direct"
  diff -u "$out/$e.direct" "$out/$e.author"
  cat "$out/$e.author"
done
cp -r "$out/translation" "$out/stale"
cp "$out/translation/AuthorFile_TapeExample.lean" "$out/stale/AuthorFile_Draw.lean"
if cli replay "$out/stale" >"$out/rejected" 2>&1; then exit 1; fi
grep -F "stale translation" "$out/rejected"
cp "$d"/{Relate,Observe,Control,Mass}.lean "$out/translation"
cd "$out/translation"
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in AuthorFile_TapeExample AuthorFile_Draw Relate Observe Control Mass; do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean" >"$f.log" 2>&1 ||
    { tail -18 "$f.log"; exit 1; }
done
cat Control.log
RUN
