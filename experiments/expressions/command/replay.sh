#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
bash "$here/../scope/projects.sh" >"$out/projects.log" 2>&1 ||
  { tail -15 "$out/projects.log"; exit 1; }
installed=$(sed -n '1s/^Evidence in //p' "$out/projects.log")
cp "$installed"/*.{lean,olean} "$here"/*.lean "$out/"
mkdir "$out/scripts"
cp scripts/project_sources.py "$out/scripts/"
sed '1s/^import SquareApplications$/import Changes/' ProofAudit.lean >"$out/ProofAudit.lean"
lake env bash -eu -s "$out" "$here" "$PWD" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in Boundary WordCommand InstalledCommand Changes ProofAudit; do
  lean -j2 -EhasSorry -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 ||
    { head -30 "$mod.log"; exit 1; }
done
grep -F '9 project modules.' ProofAudit.log
grep -F 'Proof audit PASSED' ProofAudit.log
printf '%s\n' WordCommand.ordinary WordCommand.concatenate WordCommand.ExactWord \
  WordCommand.concatenate_correct ScopedWords.parsePair WordCommand.preview >ordinary.expected
inspect() { lean -j2 --run "$3" "$1" Changes "$2"; }
tool="$3/scripts/InspectEntry.lean"
inspect ordinary.expected WordCommand.ordinary "$tool"
inspect "$2/../scope/Pair.expected" Projects.P_Pair.entry_words "$tool"
inspect "$2/../scope/Alarm.expected" Projects.P_Alarm.entry_sensor "$tool"
python3 -u "$2/observe.py"
RUN
