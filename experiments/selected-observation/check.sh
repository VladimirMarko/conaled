#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
cd "$repo"
if [[ $# -gt 1 ]]; then echo 'usage: check.sh [new-artifact-directory]' >&2; exit 2; fi
if [[ $# -eq 1 ]]; then mkdir "$1"; artifacts=$(cd "$1" && pwd)
else artifacts=$(mktemp -d /tmp/conaled-selected-observation.XXXXXX); fi
files=(Applications/OracleComputation/SelectedObservation.lean Examples/SelectedObservation.lean scripts/SelectedObservationTest.lean experiments/selected-observation/Main.lean experiments/selected-observation/Negative.lean experiments/selected-observation/check.sh)
{ git rev-parse HEAD; lake env lean --version; sha256sum lean-toolchain lake-manifest.json "${files[@]}"; } > "$artifacts/inputs.txt"
sha256sum "${files[@]}" > "$artifacts/sources.sha256"
lake build Examples.SelectedObservation > "$artifacts/build.txt" 2>&1
lake env lean -EhasSorry experiments/selected-observation/Negative.lean > "$artifacts/negative.txt" 2>&1
lake env lean -EhasSorry --run scripts/SelectedObservationTest.lean | tee "$artifacts/runtime.txt"
expected='first=3 composed=4 missing=query effective=4 early=unknown closure=3 dependent=0 fifo=3 parser=left changed=query wrong-primitive=0'
[[ $(cat "$artifacts/runtime.txt") == "$expected" ]]
lake env lean -EhasSorry --run experiments/selected-observation/Main.lean > "$artifacts/main.txt"
lake env lean -EhasSorry -c "$artifacts/Main.c" experiments/selected-observation/Main.lean
lake env lean -EhasSorry -c "$artifacts/SelectedObservation.c" Applications/OracleComputation/SelectedObservation.lean
lake env lean -EhasSorry -c "$artifacts/Examples.c" Examples/SelectedObservation.lean
python3 - "$artifacts" <<'PY'
from pathlib import Path
import sys
root = Path(sys.argv[1])
for filename in ['Main.c', 'SelectedObservation.c', 'Examples.c']:
    text = (root / filename).read_text()
    for forbidden in ['haltingAnswer', 'Classical_choose', 'Erased_out']:
        assert forbidden not in text, (filename, forbidden)
text = (root / 'Examples.c').read_text()
for name in ['capturedFirst', 'dependentPayload', 'ExistingClient_fifo', 'ExistingClient_parser']:
    assert name in text, name
(root / 'inspection.txt').write_text(
    'Generated C contains selected closure/index/FIFO/parser values and no haltingAnswer, '
    'Classical_choose or Erased_out references. C was inspected, not linked/executed. '
    'runtime.txt records actual Lean --run execution.\n')
PY
sha256sum "$artifacts"/*.c > "$artifacts/generated.sha256"
sha256sum --check "$artifacts/sources.sha256" > "$artifacts/stability.txt"
echo "PASS: $artifacts"
