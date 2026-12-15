#!/usr/bin/env bash
# Use the original and exchanged joint evidence directories and their two inputs.
set -euo pipefail
ulimit -c 0
d=$(realpath "$(dirname "$0")")
old=$(realpath "$1")
edit=$(realpath "$2")
o=$(realpath "$3")
r=$(realpath "$4")
t=$(mktemp -d)
echo "Cross in $t"
cp "$d"/{First,Paths,Cross,SwappedTree,RenamedTree,ChangedTree,SwappedCompare,RenamedCompare,ChangedCompare}.lean "$t/"
lake env bash -eu -s "$t" "$old" "$edit" "$o" "$r" <<'RUN'
cd "$1"
lib="$PWD:$2/proof:$5/support:$4/ref:$LEAN_PATH"
compile() {
  local cap=4096
  if [[ $1 == *Tree ]];then cap=6144;fi
  command time -f "%e %M" -o "$1.cost" timeout 90s lean -j1 -M"$cap" -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { head -10 "$1.log"|cut -c1-180;exit 1; }
}
export LEAN_PATH="$lib"
compile Paths
for k in Swapped Changed Renamed;do
  case "$k" in
    Swapped) source=$3/live ;;
    Changed) source=$5/changed ;;
    Renamed) source=$5/renamed ;;
  esac
  export LEAN_PATH="$source:$lib"
  compile "${k}Tree"
  export LEAN_PATH="$lib"
  compile "${k}Compare"
done
export LEAN_PATH="$2/live:$lib"
compile Cross
compile First
RUN
