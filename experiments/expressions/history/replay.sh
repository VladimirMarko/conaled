#!/usr/bin/env bash
# Pass the absolute evidence directory from choices/replay.sh.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$(realpath "$1")
out=$(mktemp -d)
echo "History evidence in $out"
test -f "$base/support/Requests.olean"
mkdir "$out/support"
cp "$d"/*.lean "$out/support/"
mkdir "$out/frozen"
cp "$d/"*.lean "$out/frozen/"
# Undo two post-task private proof spelling corrections.
sed -i "s/exact_levels/exactLevels/g;s/ordered_owners/orderedOwners/g" "$out/frozen/Ordered.lean"
(cd "$out/frozen";sha256sum -c "$d/frozen.sha256")
lake env bash -eu -c '
  d=$1
  base=$2
  out=$3
  cd "$out/support"
  export LEAN_PATH="$PWD:$base/support:$LEAN_PATH" PYTHONPATH="$base/support"
  for name in Mark Ordered Place Edit Replay Rename Boundary Across Predicate After Evidence CheckHistory;do
    lean -j1 -EhasSorry -o "$name.olean" "$name.lean" >"$name.log" 2>&1 ||
      { tail -15 "$name.log";exit 1; }
  done
  python3 "$d/cases.py" "$base" "$out"
  if python3 "$d/domain.py" "$out" >"$out/domain.log" 2>&1;then exit 1;fi
  grep -F "unknown name X" "$out/domain.log"
  (
    cd "$base/support"
    python3 omit.py "$out/moved/draft.forms" --offer "$out/shift"
    python3 omit.py "$d/predicate.forms" --offer "$out/predicate"
    python3 "$d/transfer.py" "$out"
  )
  bash "$d/controls.sh" "$base" "$out"
' _ "$d" "$base" "$out"
