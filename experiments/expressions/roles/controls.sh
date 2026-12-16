#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
root=$(mktemp -d)
echo "Role evidence in $root"
cp "$d/Summary.lean" "$d/Client.forms" "$root"
export LEAN_PATH="$root${LEAN_PATH:+:$LEAN_PATH}"
lake env bash -eu -c 'cd "$1";lean -j1 -EhasSorry -o Summary.olean Summary.lean' _ "$root"
role() { lake env python3 -B "$d/role.py" "$root/Client.forms" "$1"; }
role upper >"$root/before"
grep -F 'v ++ u' "$root/before"
sed -i 's/(Segment roll) upper/(Segment carry) upper/' "$root/Client.forms"
role upper >"$root/after"
grep -F 'u ++ v' "$root/after"
if cmp -s "$root/before" "$root/after"; then exit 1; fi
if role observe >"$root/missing" 2>&1; then exit 1; fi
grep -F 'no registered projection law' "$root/missing"
# The named law itself can change in a new library.
cp "$d/Client.forms" "$root/"
sed -e 's/roll/renamingTemp/g;s/carry/roll/g;s/renamingTemp/carry/g' "$d/Summary.lean" >"$root/Summary.lean"
lake env bash -eu -c 'cd "$1";lean -j1 -EhasSorry -o Summary.olean Summary.lean' _ "$root"
python3 -B scripts/forms-project.py check "$root/Client.forms" >"$root/stillchecks"
if role upper >"$root/stale" 2>&1; then exit 1; fi
grep -F 'Type mismatch' "$root/stale"
