#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
bash "$here/../typedpull/replay.sh" >"$out/typed.log" 2>&1 ||
  { tail -15 "$out/typed.log"; exit 1; }
typed=$(sed -n '1s/^Evidence in //p' "$out/typed.log")
base=$(sed -n '1s/^Evidence in //p' "$typed/emitted.log")
fusion=$(sed -n '1s/^Evidence in //p' "$base/fusion.log")
held=$(sed -n '1s/^Evidence in //p' "$fusion/held.log")
cp "$here"/*.lean "$out/"
mkdir "$out/scripts"
cp scripts/project_sources.py "$out/scripts/"
sed '1s/^import SquareApplications$/import StageTrials/' ProofAudit.lean >"$out/ProofAudit.lean"
lake env bash -eu -s "$out" "$typed" "$base" "$fusion" "$held" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$3:$4:$5:$LEAN_PATH"
# Replay both saved traces before the search module exists.
for mod in AdmitStage OpenStage StageSearch StageTrials ProofAudit; do
  lean -j2 -EhasSorry -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 ||
    { head -30 "$mod.log"; exit 1; }
done
cat OpenStage.log StageTrials.log
grep -F '4 project modules.' ProofAudit.log
grep -F 'Proof audit PASSED' ProofAudit.log
RUN
