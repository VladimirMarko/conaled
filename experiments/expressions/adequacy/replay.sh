#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
bash "$here/../words/replay.sh" >"$out/words.log" 2>&1 ||
  { tail -15 "$out/words.log"; exit 1; }
base=$(sed -n '1s/^Evidence in //p' "$out/words.log")
lake build Applications.Progress.Streams >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
cp "$here"/*.lean "$out/"
mkdir "$out/scripts"
cp scripts/project_sources.py "$out/scripts/"
sed '1s/^import SquareApplications$/import Inspect/' ProofAudit.lean >"$out/ProofAudit.lean"
lake env bash -eu -s "$out" "$base" "$here" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$LEAN_PATH"
for mod in Promises Orders Delivery Inspect ProofAudit; do
  lean -j2 -EhasSorry -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 ||
    { head -30 "$mod.log"; exit 1; }
done
for fixture in words streams; do
  lean -j2 -EhasSorry --run Inspect.lean "$fixture" | tee "$fixture.out"
done
python3 "$3/oracle.py" words.out streams.out
grep -F '4 project modules.' ProofAudit.log
grep -F 'Proof audit PASSED' ProofAudit.log
RUN
