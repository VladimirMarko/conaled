#!/usr/bin/env bash
set -euo pipefail
old=$(realpath "$1")
cross=$(realpath "$2")
o=$(realpath "$3")
r=$(realpath "$4")
t=$(mktemp -d)
echo "Cost in $t"
ulimit -c 0
lake env bash -eu -s "$t" "$old" "$cross" "$o" "$r" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$3:$2/proof:$2/live:$5/support:$4/ref:$LEAN_PATH"
trial() {
  local m=$1
  local status=0
  command time -f '%e %M' -o "$m.cost" timeout 45s lean -j1 -M4096 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || status=$?
  echo "$m $status $(tail -1 "$m.cost")"
  if [[ $status != 0 ]];then
    head -4 "$m.log"|cut -c1-130
    if [[ $status != 124 ]] && ! grep -Eqi 'memory|heartbeats|recursion depth' "$m.log";then exit 1;fi
  fi
}
cp "$2/proof/"{Proof,ClosedTable,Rows}.lean .
for m in Proof ClosedTable Rows;do trial "$m";test -s "$m.olean";done
echo 'import Checked' >ImportOnly.lean
trial ImportOnly
for m in Reuse1 Reuse2;do
  cat >"$m.lean" <<'LEAN'
import Checked
open SquareKit.Author
private theorem retained : AuthorText.user_run AuthorText.user_example singleTail
    [false] [true] (pushTail [true,true]) = ([false,true,false,false,true],[true,true],()) :=
  (certified _).2.2
LEAN
  trial "$m"
done
for m in Early Late Positive;do
  cat >"$m.lean" <<'LEAN'
import Rows
import ChangedTree
import Explain
open AuthorSource Frontier

noncomputable def before : Snapshot := fun n => Slice.items.lookup n
noncomputable def after : Snapshot := fun n => Changed.items.lookup n
noncomputable def ok : Snapshot := fun n => Other.items.lookup n
LEAN
  case "$m" in
    Positive) echo 'theorem identical : verify before ok roots Slice.ends Slice.keys = true := by decide +kernel' >>"$m.lean" ;;
    *) order=Slice.keys
       if [[ $m == Early ]]; then order=Slice.keys.reverse;fi
       echo "theorem different : first before after (Slice.keys ++ Slice.ends) $order = some (\`SquareKit.Author.payload, .different) := by decide +kernel" >>"$m.lean" ;;
  esac
  trial "$m"
done
RUN
