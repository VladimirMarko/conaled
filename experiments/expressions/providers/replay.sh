#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Applications.FRP.FiniteSumReactive >"$out/build" 2>&1 || { tail -20 "$out/build"; exit 1; }
bash "$here/../typedpull/replay.sh" >"$out/prior" 2>&1 || { tail -20 "$out/prior"; exit 1; }
evidence() { sed -n '1s/^Evidence in //p' "$1"; }
typed=$(evidence "$out/prior")
base=$(evidence "$typed/emitted.log")
fusion=$(evidence "$base/fusion.log")
held=$(evidence "$fusion/held.log")
lake env bash -eu -s "$here" "$out/local" "$typed:$base:$fusion:$held" <<'RUN'
here=$1 root=$2 repo=$PWD
export LEAN_PATH="$3:$LEAN_PATH"
export PYTHONPATH="$here/../install:$here/../typedpull:$here/../emitted"
python3 -B "$here/providers.py" "$root"
cd "$root"
export LEAN_PATH="$PWD:$LEAN_PATH"
mkdir scripts
cp "$repo/scripts/project_sources.py" scripts/
{ echo 'import Caller'; echo 'import Chosen'; echo 'import Full'; echo 'import Consumer'
  tail -n+2 "$repo/ProofAudit.lean"; } >ProofAudit.lean
lean -j2 -EhasSorry ProofAudit.lean >audit 2>&1 || { tail -20 audit; exit 1; }
grep 'project modules' audit
grep 'Proof audit PASSED' audit
RUN
