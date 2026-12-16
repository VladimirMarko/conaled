#!/usr/bin/env bash
# Run in the repository shell from its root.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Draw evidence in $out"
bash "$d/../draw/manual.sh" "$out/base"
lake build Examples.ExpressionLibrary Examples.ProjectEntry Examples.UnaryReadings >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
cp "$d/../extension/"{Combined,Kit}.lean "$d/../contextual/InspectGoal.lean" "$out/base/"
export LEAN_PATH="$out/base${LEAN_PATH:+:$LEAN_PATH}"
lake env bash -eu -c '
  cd "$1"
  for f in Combined Kit InspectGoal;do lean -j1 -EhasSorry -o "$f.olean" "$f.lean";done
' _ "$out/base"
cp "$d/Reference.lean" "$out/base/"
lake env bash -eu -c '
  cd "$1"
  lean -j1 -EhasSorry -o Reference.olean Reference.lean
  lean -j1 -EhasSorry --run Reference.lean 10 01 0110
' _ "$out/base"
cmp "$d/plain/Trial.forms" "$d/assisted/Trial.forms"
for mode in original plain assisted wrong; do
  p=$out/$mode
  mkdir "$p"
  case $mode in
    original) src=$d; law=Intent ;;
    wrong) src=$d/wrong; law=Mistake ;;
    *) src=$d/$mode; law=Change ;;
  esac
  cp "$d/../draw/TapeExample.forms" "$src/Trial.forms" "$p/"
  cli() { python3 -B scripts/forms-project.py "$1" "$p/Trial.forms" "${@:2}"; }
  cli emit "$p/build"
  cli replay "$p/build" >"$p/check.log" 2>&1 || { tail -20 "$p/check.log"; exit 1; }
  cli inspect "$d/Trial.expected"
  cp "$d/$law.lean" "$p/build/"
  lake env bash -eu -s "$p/build" "$law" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for f in AuthorFile_TapeExample AuthorFile_Trial "$2";do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean" >"$f.log" || { tail -20 "$f.log"; exit 1; }
done
RUN
  if [[ $law == Change ]]; then
    cp "$d/Compare.lean" "$p/build/"
    lake env bash -eu -c '
      cd "$1"
      export LEAN_PATH="$PWD:$LEAN_PATH"
      lean -j1 -EhasSorry -o Compare.olean Compare.lean
    ' _ "$p/build"
  fi
  echo "checked $mode $law"
done
cp "$d/Change.lean" "$out/wrong/build/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  if lean -j1 -EhasSorry Change.lean >reject;then exit 1;fi
  grep -F "user_action" reject
  grep -F "evaluate user_first" reject
' _ "$out/wrong/build"
lake env python3 -B "$d/controls.py" "$out"
