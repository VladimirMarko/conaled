#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$1
mkdir "$out"
lake build Applications.Languages.WitnessTrie Applications.Languages.IndexedCompositional \
  Applications.Languages.ParserBridge Examples.IndexedParserComposition \
  Examples.ProjectEntry Examples.ProjectWords >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
cp "$d"/{Answer,Resume,Open,Realize,Forget,Marked,PolicyTest,Scope,Grammar,See,Recover,Cases,Service,Consumer,Direct}.lean "$out"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for f in Answer Resume Open Realize Forget Marked PolicyTest Scope Grammar See Recover Cases Service Consumer Direct; do
    lean -j1 -EhasSorry -o "$f.olean" "$f.lean"
  done
' _ "$out"
