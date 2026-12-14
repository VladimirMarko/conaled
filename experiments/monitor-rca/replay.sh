#!/usr/bin/env bash
# Run from the conaled root with an isolated revmat checkout.
set -euo pipefail
pin=5e25cc92773cd1e54ceca1b32a0372769a763bfa
root=$PWD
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
printf 'import RichControls\nimport RichBridge\n' >"$out/SquareApplications.lean"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for name in SquareKit/Temporal/{Monitor,Compactness} Monitor Syntax Instances Dense \
      Reversal Bridge Countermodel Until RichCodes Direct RichReversal RichBridge \
      Graphs Tables TreeSentence Windows Sentences \
      LKContexts LKFresh LKBranch LKConnectives LKTermModel LKCover LKNormalize \
      LKPortable LKMonitor RichCases RichRead RichWidth RichTables RichQueries \
      RichPrinciples RichControls SquareApplications; do
    echo "Checking $name"
    lean -EhasSorry -R "$PWD" -o "$name.olean" "$name.lean"
  done
  lean -EhasSorry ProofAudit.lean
' _ "$out"
