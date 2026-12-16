#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
cp -r "$d/." "$out/"
cp "$d/../dialects"/{Root.lean,surface.py} "$out/"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
# Restore the final blank separator from the measured Lean starter.
for f in lean/starter runs/*/lean/*/starter; do echo >>"$f"; done
bash matrix
python3 -B stats.py >actual
cmp counts actual
RUN
