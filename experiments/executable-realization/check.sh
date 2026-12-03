#!/usr/bin/env bash
set -euo pipefail
# Run through direnv exec . from the repository root. All products stay outside it.
repo=$(cd "$(dirname "$0")/../.." && pwd)
cd "$repo"
if [[ $# -gt 1 ]]; then
  echo 'usage: check.sh [new-artifact-directory]' >&2
  exit 2
fi
if [[ $# -eq 1 ]]; then
  mkdir "$1"
  artifacts=$(cd "$1" && pwd)
else
  artifacts=$(mktemp -d /tmp/conaled-realization.XXXXXX)
fi
export LEAN_PATH="$artifacts"
experiment=experiments/executable-realization
{
  git rev-parse HEAD
  lean --version
  sha256sum lean-toolchain Squares.lean "$experiment"/*.lean "$experiment/check.sh"
} > "$artifacts/inputs.txt"
lean -EhasSorry -o "$artifacts/Squares.olean" -c "$artifacts/Squares.c" Squares.lean
for module in Realization Examples; do
  lean -EhasSorry -R "$experiment" -o "$artifacts/$module.olean" \
    -c "$artifacts/$module.c" "$experiment/$module.lean"
done
lean -EhasSorry -R "$experiment" -o "$artifacts/Negative.olean" "$experiment/Negative.lean"
lean -EhasSorry -R "$experiment" "$experiment/Audit.lean" | tee "$artifacts/audit.txt"
lean -EhasSorry -R "$experiment" --run "$experiment/Examples.lean" > "$artifacts/interpreted.txt"
leanc -O2 -o "$artifacts/run" "$artifacts/Squares.c" "$artifacts/Realization.c" "$artifacts/Examples.c"
"$artifacts/run" | tee "$artifacts/native.txt"
expected='horizontal=42 vertical=41 recovered-middle=42 indexed=42 indexed-vertical=41 higher=42 csimp=41'
[[ $(cat "$artifacts/native.txt") == "$expected" ]]
cmp "$artifacts/interpreted.txt" "$artifacts/native.txt"
python3 - "$artifacts" <<'PY'
from pathlib import Path
import sys
root = Path(sys.argv[1])
texts = {n: (root / f'{n}.c').read_text() for n in ('Realization', 'Examples')}
for name, text in texts.items():
    for forbidden in ('Erased_out', 'Classical_choose', 'incrementModel', 'upperModel',
                      'lowerModel', 'originalClosure', 'chosenAdd', 'chosenStaged'):
        assert forbidden not in text, (name, forbidden)
# Preserve the actual generated functions used in this inspection, not a
# substitute implementation. Full C sources are retained beside this excerpt.
selected = ('horizontal___redArg', 'vertical___redArg', 'runTwice', 'runPasted',
            'runIndexed', 'runIndexedVertical', 'runHigher', 'runCsimp')
with (root / 'inspection.txt').open('w') as out:
    for suffix in selected:
        symbol = 'l_ExecutableRealization_' + ('' if '___redArg' in suffix else 'Examples_') + suffix
        matches = []
        for text in texts.values():
            for chunk in text.split('LEAN_EXPORT '):
                first = chunk.split('\n', 1)[0]
                if f'{symbol}(' in first and first.endswith('{'):
                    depth = 0
                    for end, char in enumerate(chunk[chunk.index('{'):], chunk.index('{')):
                        depth += (char == '{') - (char == '}')
                        if depth == 0:
                            matches.append('LEAN_EXPORT ' + chunk[:end + 1] + '\n')
                            break
        assert len(matches) == 1, (symbol, len(matches))
        out.write(matches[0] + '\n')
print('Generated C: no hidden-model/choice symbols; selected function bodies retained in inspection.txt')
PY
sha256sum "$artifacts"/*.c "$artifacts"/*.olean "$artifacts/run" > "$artifacts/outputs.sha256"
echo "PASS: artifacts and input identities in $artifacts"
