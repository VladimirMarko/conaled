#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
cd "$repo"
if [[ $# -gt 1 ]]; then echo 'usage: check.sh [new-artifact-directory]' >&2; exit 2; fi
if [[ $# -eq 1 ]]; then
  mkdir "$1"
  artifacts=$(cd "$1" && pwd)
else
  artifacts=$(mktemp -d /tmp/conaled-higher-realization.XXXXXX)
fi
export LEAN_PATH="$artifacts"
experiment=experiments/executable-higher-order
modules=(Squares Compiler SquareCompiler SquareKit/ExecutableRealization SquareKit/ExecutableFunction SquareKit/ExecutableSquareCompiler Examples/ExecutableHigherOrder)
{
  git rev-parse HEAD
  lean --version
  sha256sum lean-toolchain "$experiment"/*.lean "$experiment/check.sh"
  for module in "${modules[@]}"; do sha256sum "$module.lean"; done
} > "$artifacts/inputs.txt"
{
  sha256sum lean-toolchain "$experiment"/*.lean "$experiment/check.sh"
  for module in "${modules[@]}"; do sha256sum "$module.lean"; done
} > "$artifacts/sources.sha256"
cs=()
for module in "${modules[@]}"; do
  mkdir -p "$artifacts/$(dirname "$module")"
  lean -EhasSorry -o "$artifacts/$module.olean" -c "$artifacts/$module.c" "$module.lean"
  cs+=("$artifacts/$module.c")
done
lean -EhasSorry -R "$experiment" -o "$artifacts/Negative.olean" "$experiment/Negative.lean"
lean -EhasSorry -R "$experiment" -o "$artifacts/Main.olean" -c "$artifacts/Main.c" "$experiment/Main.lean"
cat > "$artifacts/Audit.lean" <<'LEAN'
import Negative
import Main
import Lean.Util.CollectAxioms
import Lean.DeclarationRange
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let owned := #[`Squares, `Compiler, `SquareCompiler, `SquareKit.ExecutableRealization,
    `SquareKit.ExecutableFunction, `SquareKit.ExecutableSquareCompiler,
    `Examples.ExecutableHigherOrder, `Negative, `Main]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    if !owned.contains env.header.moduleNames[index.toNat]! then continue
    if info.isUnsafe then
      if (declRangeExt.find? env name).isSome then
        throwError "User-written unsafe declaration: {name}"
      continue
    count := count + 1
    for ax in ← Lean.collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Forbidden axiom {ax} in {name}"
  unless count > 0 do throwError "Empty audit"
  logInfo m!"Audited {count} safe declarations"
LEAN
lean -EhasSorry "$artifacts/Audit.lean" | tee "$artifacts/audit.txt"
lean -EhasSorry -R "$experiment" --run "$experiment/Main.lean" > "$artifacts/interpreted.txt"
leanc -O2 -o "$artifacts/run" "${cs[@]}" "$artifacts/Main.c"
"$artifacts/run" | tee "$artifacts/native.txt"
expected='captured=(12, true) twice=19 composed=15 left=10 right=21 let=98 decoder=12 evidence=true direct=(12, true) vertical=(12, true) independent-a=28 independent-b=46'
[[ $(cat "$artifacts/native.txt") == "$expected" ]]
cmp "$artifacts/interpreted.txt" "$artifacts/native.txt"
python3 - "$artifacts" <<'PY'
from pathlib import Path
import sys
root = Path(sys.argv[1])
paths = [root / 'SquareKit/ExecutableFunction.c', root / 'SquareKit/ExecutableSquareCompiler.c', root / 'Examples/ExecutableHigherOrder.c']
for path in paths:
    text = path.read_text()
    for forbidden in ('Erased_out', 'Classical_choose', 'HigherOrder_chosen(', 'HigherOrder_chosen___', 'l_Examples_ExecutableHigherOrder_meaning', 'l_Examples_ExecutableHigherOrder_chosenBase', 'l_Examples_ExecutableHigherOrder_originalPrimitives', 'l_Examples_ExecutableHigherOrder_IndependentCaller_hidden'):
        assert forbidden not in text, (path, forbidden)
text = (root / 'Examples/ExecutableHigherOrder.c').read_text()
with (root / 'inspection.txt').open('w') as out:
    for suffix in ('returned', 'runCaptured', 'runTwice', 'runComposed', 'runChosenDecoder'):
        symbol = 'l_Examples_ExecutableHigherOrder_' + suffix
        found = []
        for chunk in text.split('LEAN_EXPORT '):
            first = chunk.split('\n', 1)[0]
            if symbol + '(' in first and first.endswith('{'):
                depth = 0
                for end, char in enumerate(chunk[chunk.index('{'):], chunk.index('{')):
                    depth += (char == '{') - (char == '}')
                    if depth == 0:
                        found.append('LEAN_EXPORT ' + chunk[:end+1])
                        break
        assert len(found) == 1, (symbol, len(found))
        out.write(found[0] + '\n\n')
print('Generated C inspected; selected bodies in inspection.txt')
PY
find "$artifacts" -name '*.c' -o -name '*.olean' | sort | xargs sha256sum > "$artifacts/outputs.sha256"
sha256sum --check "$artifacts/sources.sha256" > "$artifacts/source-stability.txt"
echo "PASS: artifacts and input identities in $artifacts"
