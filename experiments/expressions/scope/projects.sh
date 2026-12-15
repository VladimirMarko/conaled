#!/usr/bin/env bash
# Run in the development shell at the project root.
set -euo pipefail
d=$(dirname "$0")
out=$(mktemp -d)
echo "Evidence in $out"
cli=(python3 scripts/forms-project.py)
lake build Examples.ExpressionLibrary Examples.ProjectEntry Examples.ProjectWords \
  Examples.ProjectReadings Examples.WordLookup >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
for name in Pair Alarm; do
  src="$d/$name.forms"
  code="$out/$name"
  "${cli[@]}" emit "$src" "$code"
  "${cli[@]}" replay "$src" "$code" >"$out/$name.check" ||
    { tail -24 "$out/$name.check"; exit 1; }
  "${cli[@]}" inspect "$src" "$d/$name.expected"
done
cp "$d/Installed.lean" "$out"/{Pair,Alarm}/*.lean "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for f in $(cat Pair/order Alarm/order) Installed; do
    lean -EhasSorry -j1 -o "$f.olean" "$f.lean" >"$f.log" 2>&1 ||
      { tail -20 "$f.log"; exit 1; }
  done
' _ "$out"
"${cli[@]}" run "$d/Pair.forms" words 0 1 >"$out/pair"
bash "$d/run.sh" example 0 1 >"$out/ordinary"
tail -2 "$out/ordinary" | diff -u - "$out/pair"
cat "$out/pair"
for i in 0 1 2 3; do
  "${cli[@]}" run "$d/Alarm.forms" sensor "$i"
done >"$out/alarms"
printf '%s\n' 0 0 0 1 | diff -u - "$out/alarms"
cat "$out/alarms"
