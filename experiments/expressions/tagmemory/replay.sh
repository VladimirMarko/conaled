#!/usr/bin/env bash
# From the root. Pass the stream, challenge and visibility output directories.
set -euo pipefail
src=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Tag evidence in $out"
cp "$src/"*.lean "$out/"
lake env bash -eu -s "$out" "$(realpath "$1")" "$(realpath "$2")" "$(realpath "$3")" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2/base:$3:$4:$LEAN_PATH"
for m in Search Reachable Labels Gaps Quotient Clients JointSize Incoming Parsed Counts;do
  lean -j1 -EhasSorry -o "$m.olean" "$m.lean"
done
RUN
python3 "$src/trial.py"
