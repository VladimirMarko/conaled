#!/usr/bin/env bash
# From the repository root in the project shell.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
draw=$(realpath "$d/../draw")
out=$(mktemp -d)
echo "Evidence in $out"
bash "$draw/manual.sh" "$out/base" >"$out/base.log" 2>&1 ||
  { tail -15 "$out/base.log"; exit 1; }
lake build Examples.ExpressionLibrary Examples.ProjectEntry >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
lake env bash -eu -c '
  export LEAN_PATH="$3/base:$LEAN_PATH"
  python3 "$1/test_session.py" "$2"
  python3 "$1/compare.py" "$2"
' _ "$d" "$draw" "$out"
