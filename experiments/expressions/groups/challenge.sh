#!/usr/bin/env bash
# Run inside the project environment with admitted providers on LEAN_PATH.
set -eu
d=$(realpath "$(dirname "$0")")
out=$(realpath "$1")
mkdir "$out/client"
c="$out/client"
cp "$d"/authors/{*.forms,*.lean} "$d/Same.lean" "$c/"
cp experiments/expressions/{guarded/{Cross,Rapid},codata/{Twin,Growth}}.forms "$c/"
PYTHONPATH=scripts:"$d" python3 -B - "$d" "$c" <<'PY'
from pathlib import Path
import sys, json
from groups import expand
d,c = map(Path, sys.argv[1:])
catalog = {"Counter": (d/"Counter.bindings").read_text()}
for path in (d/"authors").glob("*.pick"):
    text, origins = expand(path.read_text(), catalog)
    (c/(path.stem+".forms")).write_text(text)
    (c/(path.stem+".trace")).write_text(json.dumps(origins))
PY
for n in DirectProof Exposure SharedProof;do
  python3 -B scripts/forms-project.py emit "$c/$n.forms" "$c/$n"
  for f in "$c/$n"/*.lean;do
    target="$c/$(basename "$f")"
    if test -f "$target";then cmp "$f" "$target";else cp "$f" "$target";fi
  done
done
cd "$c"
export LEAN_PATH="$c:$LEAN_PATH"
cat DirectProof/order Exposure/order SharedProof/order | awk '!seen[$0]++' >order
printf '%s\n' ExplicitOracle SelectedEvidence SharedOracle SharedSteps Same >>order
while read -r n;do
  lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
    { tail -12 "$n.log";exit 1; }
done <order
