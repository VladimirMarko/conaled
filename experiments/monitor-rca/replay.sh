#!/usr/bin/env bash
# Run from the conaled root with an isolated revmat checkout.
set -euo pipefail
pin=5e25cc92773cd1e54ceca1b32a0372769a763bfa
root=$PWD
mode=${2-}
if [[ $# != 1 && ( $# != 3 || ( $mode != export && $mode != check ) || -z ${3-} ) ]]; then
  echo "usage: replay.sh REVMAT [export|check PATH]" >&2
  exit 2
fi
path=${3-}
if [[ $# == 3 && $path != /* ]]; then path="$root/$path"; fi
cd "${1:?supply the path to the pinned revmat checkout}"
if [[ $(git rev-parse HEAD) != "$pin" || -n $(git status --porcelain) ]]; then
  echo "Expected revmat at $pin with a clean checkout" >&2
  exit 1
fi

lake build ReverseMath.Principles.TreePaths ReverseMath.OmegaModel.Separation \
  ReverseMath.Deduction.Calculus Foundation.FirstOrder.Tarski.Eq Mathlib.Tactic
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/SquareKit/Temporal" "$out/scripts"
cp "$root"/experiments/monitor-rca/*.lean "$out/"
cp "$root"/SquareKit/Temporal/{Monitor,Compactness}.lean "$out/SquareKit/Temporal/"
cp "$root"/scripts/project_sources.py "$out/scripts/"
cp "$root"/ProofAudit.lean "$out/"
printf 'import RichControls\nimport RichBridge\nimport ProofMain\n' >"$out/SquareApplications.lean"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for name in SquareKit/Temporal/{Monitor,Compactness} Monitor Syntax Instances Dense \
      Reversal Bridge Countermodel Until RichCodes Direct RichReversal RichBridge \
      Graphs Tables TreeSentence Windows Sentences \
      LKContexts LKFresh LKBranch LKConnectives LKTermModel LKCover LKNormalize \
      LKPortable LKMonitor RichCases RichRead RichWidth RichTables RichQueries \
      RichPrinciples RichControls ProofLeaves ProofTree ProofStream ProofDecode \
      ProofPacket ProofCheck ProofExamples ProofMain SquareApplications; do
    echo "Checking $name"
    lean -EhasSorry -R "$PWD" -o "$name.olean" "$name.lean"
  done
  lean -EhasSorry ProofAudit.lean
  lean -EhasSorry --run ProofMain.lean export example.rca
  lean -EhasSorry --run ProofMain.lean check example.rca >accepted 2>&1
  grep -Fxq "Accepted induction (or) and two-member existence." accepted
  python3 - <<"PY"
from pathlib import Path
b = bytearray(Path("example.rca").read_bytes())
if b != bytes([82,1,1,1,0,10,0,11,7,9,7,9,1,21,22,21,22,23,24,25,9,25,7,26,0,12,13,33,30,32]):
    raise SystemExit("Unexpected proof encoding")
b[9] = 7
Path("captured.rca").write_bytes(b)
PY
  status=0
  lean -EhasSorry --run ProofMain.lean check captured.rca >rejected 2>&1 || status=$?
  test "$status" = 1
  grep -Fq "Fault.capture" rejected
  if [[ -n $2 ]]; then lean -EhasSorry --run ProofMain.lean "$2" "$3"; fi
' _ "$out" "$mode" "$path"
