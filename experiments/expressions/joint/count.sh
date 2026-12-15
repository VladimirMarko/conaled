#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
d=$(realpath "$(dirname "$0")")
o=$(realpath "$1")
r=$(realpath "$2")
t=$(mktemp -d)
echo "Selections in $t"
s=experiments/expressions/scope
lake build Examples.ProjectReadings Examples.ProjectWords Examples.ExpressionLibrary >"$t/build.log" 2>&1
for name in Pair Alarm;do
  python3 scripts/forms-project.py emit "$s/$name.forms" "$t/$name"
  cp "$d/Count.lean" "$s/$name.expected" "$t/$name/"
  printf 'import Count\nimport AuthorFile_%s\n#probeEntry "%s.expected"\n' "$name" "$name" >"$t/$name/Fields.lean"
  head -2 "$t/$name/Fields.lean" >"$t/$name/Imports.lean"
  lake env bash -eu -s "$t/$name" "$o" "$r" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$3/support:$2/ref:$LEAN_PATH"
for m in $(cat order) Count Imports Fields;do
  command time -f '%e %M' -o "$m.cost" timeout 60s lean -EhasSorry -j1 -M6144 -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
     { head -12 "$m.log"|cut -c1-160;exit 1; }
done
cat Fields.log
RUN
done
