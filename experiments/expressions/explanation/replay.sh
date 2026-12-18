#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
bash "$here/../words/replay.sh" >"$out/words.log" 2>&1 ||
  { tail -15 "$out/words.log"; exit 1; }
base=$(sed -n '1s/^Evidence in //p' "$out/words.log")
lake build Examples.JointChoices Examples.ObservationRequirements >"$out/build" 2>&1 ||
  { tail -15 "$out/build"; exit 1; }
cp "$here"/*.{lean,json,py} "$out/"
mkdir "$out/scripts"
cp scripts/project_sources.py "$out/scripts/"
lake env bash -eu -s "$out" "$base" "$PWD" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$LEAN_PATH"
python3 -B test_explain.py
python3 -B explain.py word.json --view detail --emit Wrong.lean
python3 -B explain.py calls.json --view detail --emit Share.lean
modules=(Meaning Receipts Bare Wrong Change Exchange Challenge Submission Stale
         Share Repair Copy OpenView Counts Transcript Defined Undefined)
{ printf 'import %s\n' "${modules[@]}"; tail -n+2 "$3/ProofAudit.lean"; } >ProofAudit.lean
for mod in "${modules[@]}" ProofAudit; do
  lean -j2 -EhasSorry -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 ||
    { head -35 "$mod.log"; exit 1; }
done
grep -F '17 project modules.' ProofAudit.log
grep -F 'Proof audit PASSED' ProofAudit.log
# Force the old proof label on the repaired order. A value test would miss it.
sed 's/witness \[false\] ≠/witness [false] =/' Stale.lean >Force.lean
if lean -j2 -EhasSorry Force.lean >Force.log 2>&1; then exit 1; fi
grep -F 'step.witness [false] = some Label.indirect' Force.log
mv Force.lean Force.rejected
RUN
