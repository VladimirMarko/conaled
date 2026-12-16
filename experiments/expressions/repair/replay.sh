#!/usr/bin/env bash
# From the repository root, with the three completed joint evidence roots.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
o=$(realpath "$1")
f=$(realpath "$2")
j=$(realpath "$3")
work=$(mktemp -d)
echo "Repair in $work"
out() { awk 'NR==1{print $NF}' "$1"; }
old=$(out "$j/same")
cross=$(out "$j/cross")
run() {
  local name=$1
  shift
  command time -f '%e %M' -o "$work/$name.cost" bash "$@" >"$work/$name" 2>&1 ||
    { tail -14 "$work/$name" >&2;exit 1; }
  head -1 "$work/$name"
}
for name in renamed swapped;do
  run "$name" "$d/words.sh" "$o" "$f" "$old" "$cross" "$(out "$j/$name")" "$name"
done
run sensor "$d/sensor.sh" "$o" "$f" "$old" "$cross" "$(out "$work/renamed")"
python3 "$d/report.py" "$j" "$(out "$work/renamed")" "$(out "$work/swapped")" "$(out "$work/sensor")"
