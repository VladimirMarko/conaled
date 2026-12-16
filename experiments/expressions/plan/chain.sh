#!/usr/bin/env bash
# From repository root, build a fresh alias chain off the same author input.
set -euo pipefail
out=$1
n=$2
dir=$3
mkdir "$dir"
python3 - "$out/trial8.forms" "$n" "$dir/input.forms" <<'PY'
import sys
from pathlib import Path
src = Path(sys.argv[1]).read_text()
last = "xref"
rows = []
for i in range(int(sys.argv[2])):
    rows.append(f"(def chain{i} () Term {last})")
    last = f"chain{i}"
old = "(def example () Term (local Letter row8"
assert src.count(old) == 1
Path(sys.argv[3]).write_text(src.replace(old,"\n".join(rows+[old.replace("row8",last)])))
PY
python3 scripts/forms.py emit "$dir/input.forms" >"$dir/Project.lean"
cp "$out/trial8/"{Installation,Link,Recovered,LawClient}.lean "$dir/"
lake env bash -eu -s "$out/base/support" "$dir" <<'RUN'
export LEAN_PATH="$2:$1:$LEAN_PATH"
cd "$2"
build() { lean -EhasSorry -j1 -o "$1.olean" "$1.lean" >"$1.log" 2>&1 || { tail -10 "$1.log";exit 1; }; }
for m in Project Installation Link; do build "$m"; done
lean -j1 -EhasSorry --run "$1/Pick.lean" input.forms write >selection
head -1 selection
for m in Selected Recovered LawClient; do build "$m"; done
RUN
