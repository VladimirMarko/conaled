#!/usr/bin/env bash
# From the repository root. Reuse the checked scoped author project.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
log=$(mktemp)
bash "$d/../relative/replay.sh" >"$log" 2>&1 || { tail -20 "$log"; exit 1; }
out=$(sed -n 's/^Evidence in //p' "$log")
echo "Evidence in $out"
mv "$log" "$out/relative.log"
lake build Examples.BoundedPrefix >"$out/bounded.log" 2>&1 ||
  { tail -15 "$out/bounded.log"; exit 1; }
cp "$d/Scoped.lean" "$out/project/"
lake env bash -eu -c '
  export LEAN_PATH="$1/project:$1/support:$LEAN_PATH"
  cd "$1/project"
  lean -j1 -EhasSorry -o Scoped.olean Scoped.lean
' _ "$out"
