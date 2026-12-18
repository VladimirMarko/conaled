#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.LexicalWork Examples.JointChoices Examples.ObservationRequirements \
  Applications.FRP.Idle >"$out/build" 2>&1 || { tail -14 "$out/build"; exit 1; }
bash "$here/../typedpull/replay.sh" >"$out/typed.log" 2>&1 || { tail -14 "$out/typed.log"; exit 1; }
evidence() { sed -n '1s/^Evidence in //p' "$1"; }
typed=$(evidence "$out/typed.log")
base=$(evidence "$typed/emitted.log")
fusion=$(evidence "$base/fusion.log")
held=$(evidence "$fusion/held.log")
cp "$here"/{Readers,Routes}.lean "$here/../explanation/Receipts.lean" "$out/"
lake env bash -eu -s "$out" "$here" "$PWD" "$typed:$base:$fusion:$held" <<'RUN'
out=$1 here=$2 repo=$3
cd "$out"
export LEAN_PATH="$out:$4:$LEAN_PATH" PYTHONPATH="$here/../explanation"
compile() {
  lean -j2 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 || { tail -20 "$1.log"; exit 1; }
}
compile Routes
python3 -B "$here/history.py" "$out"
python3 -B "$here/test_installation.py" "$out"
compile Receipts
audit() (
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  mkdir scripts
  cp "$repo/scripts/project_sources.py" scripts/
  { echo 'import InspectPull'; shift; for mod in "$@"; do echo "import $mod"; done
    tail -n+2 "$repo/ProofAudit.lean"; } >ProofAudit.lean
  compile ProofAudit
  grep -F 'project modules.' ProofAudit.log
  grep -F 'Proof audit PASSED' ProofAudit.log
)
# All three distinct successful separate builds. Check the observation changes
# in the last one with the actual generated programs and the two fixed readers.
audit first
audit fill
cp Routes.{lean,olean} Receipts.{lean,olean} Readers.lean Requests.lean proof/
(cd proof; export LEAN_PATH="$PWD:$LEAN_PATH"; compile Readers; compile Requests)
audit proof Routes Requests
RUN
