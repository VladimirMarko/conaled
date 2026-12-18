#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build SquareKit.FirstOrderEquations Mathlib.Data.ZMod.Basic >"$out/build.log"
bash "$here/../typedpull/replay.sh" >"$out/typed.log" 2>&1 ||
  { tail -15 "$out/typed.log"; exit 1; }
typed=$(sed -n '1s/^Evidence in //p' "$out/typed.log")
base=$(sed -n '1s/^Evidence in //p' "$typed/emitted.log")
fusion=$(sed -n '1s/^Evidence in //p' "$base/fusion.log")
held=$(sed -n '1s/^Evidence in //p' "$fusion/held.log")
mkdir "$out/thin"
cp "$out/typed.log" "$here/StreamRequest.lean" "$out/thin/"
cp "$here"/*.lean "$out/"
mkdir "$out/scripts"
cp scripts/project_sources.py "$out/scripts/"
sed '1s/^import SquareApplications$/import StreamChecks/' ProofAudit.lean >"$out/ProofAudit.lean"
lake env bash -eu -s "$out" "$typed" "$base" "$fusion" "$held" <<'RUN'
cd "$1/thin"
export LEAN_PATH="$PWD:$2:$3:$4:$5:$LEAN_PATH"
# Test the ordinary execution view before the theory modules exist.
lean -j2 -EhasSorry -o StreamRequest.olean StreamRequest.lean
RUN
export here out
lake env bash -euo pipefail <<'TEST'
printf 'rapid\n' >"$out/changed"
ask() { bash "$here/ask.sh" "$out/thin" "$@"; }
ask "$here/provider" run >"$out/first"
ask "$out/changed" run >"$out/edited"
ask "$here/provider" cost >"$out/base.cost"
ask "$out/changed" cost >"$out/edited.cost"
ask "$out/changed" explain | grep -Fx '(false, 3, 4)'
if ask "$out/changed" alternate; then exit 1; else test "$?" = 3; fi
TEST
lake env bash -eu -s "$out" "$typed" "$base" "$fusion" "$held" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$3:$4:$5:$LEAN_PATH"
for mod in StreamRequest StreamLaw StreamModels StreamBridge StreamClient StreamChecks ProofAudit; do
  lean -j2 -EhasSorry -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 ||
    { head -30 "$mod.log"; exit 1; }
done
grep -F '6 project modules.' ProofAudit.log
grep -F 'Proof audit PASSED' ProofAudit.log
RUN
lake env bash -euo pipefail <<'TEST'
ask() { bash "$here/ask.sh" "$out" "$@"; }
ask "$here/provider" derive >"$out/proof"
grep -F ClockLaw.agreement "$out/proof"
ask "$out/changed" derive >"$out/fallback"
grep -F ClockLaw.obstruction "$out/fallback"
ask "$here/provider" alternate >"$out/display"
cd "$out"
{ cat first edited base.cost edited.cost; tail -1 display; } >rows
diff -u StreamChecks.log rows
cat rows
TEST
