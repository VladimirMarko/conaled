#!/usr/bin/env bash
# From repository root. Use completed materialize and frontier evidence directories.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
o=$(realpath "$1")
r=$(realpath "$2")
logs=$(mktemp -d)
echo "Evidence in $logs"
step() {
  local log=$logs/$1
  shift
  bash "$@" >"$log" 2>&1 || { tail -15 "$log" >&2;exit 1; }
  head -1 "$log"
}
output() { awk 'NR==1{print $NF}' "$logs/$1"; }
for mode in same renamed swapped snoc;do
  step "$mode" "$d/run.sh" "$o" "$r" "$mode"
done
old=$(output same)
step cross "$d/cross.sh" "$old" "$(output swapped)" "$o" "$r"
step projection "$d/expand.sh" "$old" "$o" "$r"
step hidden "$d/hidden.sh" "$old" "$(output projection)" "$o" "$r"
step small "$d/small.sh" "$old" "$o" "$r"
step caller "$d/caller.sh"
step selections "$d/count.sh" "$o" "$r"
