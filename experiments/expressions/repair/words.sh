#!/usr/bin/env bash
# Same installation inputs as the completed joint replay.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
o=$(realpath "$1")
f=$(realpath "$2")
old=$(realpath "$3")
cross=$(realpath "$4")
pair=$(realpath "$5")
mode=$6
case $mode in
  swapped) answer=true,false,true,true,false; key=AuthorText.user_targets ;;
  renamed) answer=false,true,false,false,true; key=SquareKit.Author.payload ;;
  *) exit 1 ;;
esac
ulimit -c 0
work=$(mktemp -d)
echo "Words $mode in $work"
cp "$d"/{Repair,Recut,Trim,Growth,Fit,InstallPair,Smaller}.lean "$work/"
cp "$pair/proof/input.forms" "$work/"
sed -e 's/^import Rows/import Restored/' -e 's/get tested/get patchBase/g' \
  -e 's/get observed/get patchLive/g' "$pair/proof/Hybrid.lean" >"$work/Combined.lean"
sed -e 's/^import Hybrid/import Combined/' -e 's/Slice.ends/Fresh.ends/' \
  -e 's/agree aligned/agree repaired/' "$pair/proof/Link.lean" >"$work/Selections.lean"
sed -e 's/^import Link/import Selections/' -e 's/Slice.ends/Fresh.ends/' \
  -e 's/Other.ends/Latest.ends/' "$pair/proof/Checked.lean" >"$work/Confirm.lean"
cat >"$work/QuoteBase.lean" <<'LEAN'
import BuildIndex
#captureJoint Fresh using exactRows
#indexJoint Fresh patchBase
LEAN
cat >"$work/QuoteLive.lean" <<'LEAN'
import BuildIndex
#captureJoint Latest using exactRows
#indexJoint Latest patchLive
LEAN
cat >"$work/Restored.lean" <<LEAN
import InstallPair
import QuoteBase
import QuoteLive
open Joint Frontier
theorem repaired (n : Lean.Name) (h : Reach (get patchBase) roots Fresh.ends n) :
    Same (get patchBase) (get patchLive) n :=
  Pair.accept (k := \`$key) (a := Fresh.$key) (es := Fresh.children.$key)
    (u := patchBase) (v := patchLive) rfl (by decide +kernel) rfl rfl rfl rfl n h
LEAN
cat >"$work/Restricted.lean" <<LEAN
import Smaller
import Rows
import QuoteBase
import QuoteLive
open Joint Frontier
theorem restricted (n : Lean.Name) (h : Reach (get patchBase) roots Fresh.ends n) :
    Same (get patchBase) (get patchLive) n :=
  Repair.smaller (k := \`$key) (a := Slice.$key) (b := Fresh.$key)
    (before := Slice.children.$key) (after := Fresh.children.$key)
    (u := patchBase) (v := patchLive) aligned rfl rfl rfl (by decide +kernel) rfl rfl rfl rfl n h
LEAN
cat >"$work/Whole.lean" <<'LEAN'
import QuoteBase
import QuoteLive
theorem equal_tables : patchBase = patchLive := rfl
LEAN
cat >"$work/Answer.lean" <<LEAN
import Project
open SquareKit.Author
theorem answer (w : Word) :
    AuthorText.user_run AuthorText.user_example singleTail [false] [true] (pushTail w) =
      ([$answer],w,()) :=
  AuthorText.user_checked singleTail [false] [true] (pushTail w)
LEAN
cat >"$work/Discover.lean" <<LEAN
import QuoteBase
import QuoteLive
import Balanced
import Installed
import Recut
open Joint Repair
set_option maxHeartbeats 800000 in
theorem changed_keys :
    Slice.keys.Perm Fresh.keys ∧ Other.keys.Perm Latest.keys ∧
    Slice.keys.filter (fun n => !matchesRow (get tested) (get patchBase) n) = [\`$key] ∧
    Other.keys.filter (fun n => !matchesRow (get observed) (get patchLive) n) = [\`$key] := by
  refine ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
LEAN
lake env bash -eu -s "$work" "$old" "$cross" "$pair" "$o" "$f" <<'RUN'
cd "$1"
lib="$1:$3:$2/proof:$6/support:$5/ref:$LEAN_PATH"
compile() {
  for m in "$@";do
    command time -f '%e %M' -o "$m.cost" timeout 100s lean -j1 -M6144 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { head -15 "$m.log"|cut -c1-160;exit 1; }
  done
}
export LEAN_PATH="$lib"
compile Repair Recut Trim Growth Fit Smaller InstallPair
export LEAN_PATH="$4/base:$lib"
compile QuoteBase
export LEAN_PATH="$4/live:$lib"
compile Answer QuoteLive
export LEAN_PATH="$lib"
compile Whole Restricted Restored Discover
export LEAN_PATH="$4/live:$lib"
compile Combined Selections Confirm
RUN
