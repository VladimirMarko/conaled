#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
d=$(realpath "$(dirname "$0")")
old=$(realpath "$1")
o=$(realpath "$2")
r=$(realpath "$3")
t=$(mktemp -d)
echo "Small in $t"
cp "$d/"{Tree,Projection,Generate,BuildIndex,Links,Proof,Rows}.lean "$t/"
for m in Balanced Installed;do
  sed 's/using exactRows/using supplierOnly/' "$d/$m.lean" >"$t/$m.lean"
done
sed 's/\[`AuthorText.user_run,`AuthorText.user_example,/\[/' "$d/ClosedTable.lean" >"$t/ClosedTable.lean"
cat >"$t/Linear.lean" <<'LEAN'
import Balanced
import Installed
open AuthorSource Frontier
theorem checked_list :
    verify (fun n => Slice.items.lookup n) (fun n => Other.items.lookup n)
      [`SquareKit.Author.pushTail] [] Slice.keys = true := by decide +kernel
LEAN
cat >"$t/Small.lean" <<'LEAN'
import Rows
import Linear

theorem bounded : Slice.ends = [] ∧ Other.ends = [] ∧ Slice.keys.length = 43 :=
  ⟨rfl,rfl,rfl⟩

theorem covered (k : Lean.Name) (p : Frontier.Reach (Joint.get tested) roots [] k) :
    Frontier.Same (Joint.get tested) (Joint.get observed) k := aligned k p
LEAN
lake env bash -eu -s "$t" "$old" "$o" "$r" <<'RUN'
cd "$1"
lib="$PWD:$4/support:$3/ref:$LEAN_PATH"
compile() {
  for m in "$@";do
    local cap=4096
    if [[ $m == Balanced || $m == Installed ]];then cap=6144;fi
    command time -f "%e %M" -o "$m.cost" timeout 45s lean -j1 -M"$cap" -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { head -10 "$m.log"|cut -c1-180;exit 1; }
    echo "$m $(cat "$m.cost")"
  done
}
export LEAN_PATH="$lib"
compile Tree Projection Generate BuildIndex Links
export LEAN_PATH="$2/base:$lib"
compile Balanced
export LEAN_PATH="$2/live:$lib"
compile Installed
export LEAN_PATH="$lib"
compile Linear Proof ClosedTable Rows Small
for source in Linear Rows;do
  echo "import $source" >"Import$source.lean"
  compile "Import$source"
  for n in 1 2;do
    client="Use$source$n"
    echo "import $source" >"$client.lean"
    if [[ $source == Linear ]];then
      cat >>"$client.lean" <<'LEAN'
open AuthorSource Frontier
private theorem retained (k : Lean.Name)
    (p : Reach (fun n => Slice.items.lookup n) [`SquareKit.Author.pushTail] [] k) :
    Same (fun n => Slice.items.lookup n) (fun n => Other.items.lookup n) k :=
  sound checked_list k p
LEAN
    else
      cat >>"$client.lean" <<'LEAN'
open Joint Frontier
private theorem retained (k : Lean.Name)
    (p : Reach (get tested) [`SquareKit.Author.pushTail] [] k) :
    Same (get tested) (get observed) k :=
  aligned k p
LEAN
    fi
    compile "$client"
  done
done
RUN
