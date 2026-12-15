#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
# Take the completed original joint replay and its materialization and frontier inputs.
d=$(realpath "$(dirname "$0")")
old=$(realpath "$1")
o=$(realpath "$2")
r=$(realpath "$3")
t=$(mktemp -d)
echo "Projection in $t"
cp "$old/base/input.forms" "$t/"
cp "$d/"{Tree,Projection,Generate,BuildIndex,Links,Balanced,Proof,ClosedTable,Installed,Rows,Scan}.lean "$t/"
sed -i 's/using exactRows/using projected/' "$t/"{Balanced,Installed}.lean
cat >"$t/Cut.lean" <<'LEAN'
import Rows
open Joint Frontier

theorem fixed : Slice.ends = [`propext] ∧ Other.ends = [`propext] := ⟨rfl,rfl⟩
theorem expanded (n : Lean.Name) (p : Reach (get tested) roots [`propext] n) :
    Same (get tested) (get observed) n := aligned n p
#print axioms expanded
LEAN
lake env bash -eu -s "$t" "$old" "$o" "$r" <<'RUN'
cd "$1"
lib="$PWD:$4/support:$3/ref:$LEAN_PATH"
compile() {
  for m in "$@";do
    echo "$m"
    command time -f "%e %M" -o "$m.cost" timeout 100s lean -j1 -EhasSorry -M6144 -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { head -12 "$m.log"|cut -c1-180;exit 1; }
  done
}
export LEAN_PATH="$lib"
compile Tree Projection Generate BuildIndex Links
export LEAN_PATH="$2/base:$lib"
compile Scan Balanced
export LEAN_PATH="$lib"
compile Proof ClosedTable
export LEAN_PATH="$2/live:$lib"
compile Installed Rows Cut
RUN
