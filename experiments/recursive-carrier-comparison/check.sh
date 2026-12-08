#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
cd "$repo"
if [[ $# -gt 1 ]]; then echo 'usage: check.sh [new-artifact-directory]' >&2; exit 2; fi
if [[ $# -eq 1 ]]; then
  mkdir "$1"
  artifacts=$(cd "$1" && pwd)
else
  artifacts=$(mktemp -d /tmp/opencode/recursive-carriers.XXXXXX)
fi
export ARTIFACTS="$artifacts"
export TMPDIR="$artifacts"
experiment=experiments/recursive-carrier-comparison
sources=(SquareKit/RecursiveCarrierComparison.lean Examples/RecursiveCarrierComparison.lean
  "$experiment/Main.lean" "$experiment/Negative.lean" "$experiment/check.sh")
sha256sum lean-toolchain lake-manifest.json "${sources[@]}" > "$artifacts/sources.sha256"
git rev-parse HEAD > "$artifacts/head.txt"
lean --version > "$artifacts/toolchain.txt"
lake build Examples.RecursiveCarrierComparison | tee "$artifacts/build.txt"
lake env lean -EhasSorry -R "$experiment" -o "$artifacts/Negative.olean" "$experiment/Negative.lean" \
  > "$artifacts/negative.txt"
lake env lean -EhasSorry -R "$experiment" -o "$artifacts/Main.olean" -c "$artifacts/Main.c" \
  "$experiment/Main.lean"
cat > "$artifacts/Audit.lean" <<'LEAN'
import Examples.RecursiveCarrierComparison
import Lean.Util.CollectAxioms
import Lean.DeclarationRange
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let owned := #[`SquareKit.RecursiveCarrierComparison, `Examples.RecursiveCarrierComparison]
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
  logInfo m!"Audited {count} safe declarations (including private declarations)"
LEAN
lake env lean -EhasSorry "$artifacts/Audit.lean" | tee "$artifacts/audit.txt"
lake env lean -EhasSorry -R "$experiment" --run "$experiment/Main.lean" 7 5 > "$artifacts/interpreted.txt"
lake env lean -EhasSorry -R "$experiment" --run "$experiment/Main.lean" 3 8 >> "$artifacts/interpreted.txt"
# Resolve only the actual generated-C import closure. Cached dependency C files
# are read-only inputs; every object and executable is built in this artifact directory.
lake env python3 - "$artifacts" <<'PY'
from pathlib import Path
import hashlib, os, re, subprocess, sys, time
root = Path(sys.argv[1])
ir_roots = [Path(p).parent.parent / 'ir' for p in os.environ['LEAN_PATH'].split(':')]
seen, ordered = set(), []
def visit(path):
    path = path.resolve()
    if path in seen:
        return
    seen.add(path)
    text = path.read_text()
    imports = next(line for line in text.splitlines() if line.startswith('// Imports:'))
    for name in re.findall(r'\bimport (?:all )?([A-Za-z0-9_.]+)', imports):
        if name.split('.')[0] in ('Init', 'Lean', 'Std', 'Lake'):
            continue
        relative = Path(name.replace('.', '/')).with_suffix('.c')
        choices = [p / relative for p in ir_roots if (p / relative).is_file()]
        if len(choices) != 1:
            raise RuntimeError(f'Expected one generated C input for {name}: {choices}')
        visit(choices[0])
    ordered.append(path)
visit(root / 'Main.c')
with (root / 'native-inputs.sha256').open('w') as out:
    for path in ordered:
        out.write(f'{hashlib.sha256(path.read_bytes()).hexdigest()}  {path}\n')
start = time.monotonic()
subprocess.run(['leanc', '-O2', '-o', str(root / 'run'), *map(str, ordered)], check=True)
(root / 'native-build.txt').write_text(
    f'{len(ordered)} generated C modules; -O2; elapsed {time.monotonic() - start:.3f}s\n')
paths = [Path('.lake/build/ir/SquareKit/RecursiveCarrierComparison.c'),
         Path('.lake/build/ir/Examples/RecursiveCarrierComparison.c')]
for path in paths:
    text = path.read_text()
    for forbidden in ('Erased_out', 'Classical_choose', 'RecursiveCarrierComparison_comparison(',
                      'RecursiveCarrierComparison_transport(',
                      'ExecutableHigherOrder_chosen(', 'ExecutableHigherOrder_originalPrimitives'):
        assert forbidden not in text, (path, forbidden)
text = paths[1].read_text()
with (root / 'inspection.txt').open('w') as out:
    for suffix in ('captured', 'runCaptured', 'runTwice', 'runPrimitive', 'runChosenDecoder'):
        symbol = 'lp_compilingWithSquares_Examples_RecursiveCarrierComparison_' + suffix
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
"$artifacts/run" 7 5 | tee "$artifacts/native.txt"
"$artifacts/run" 3 8 | tee -a "$artifacts/native.txt"
cat > "$artifacts/expected.txt" <<'OUT'
captured=(12, true) twice=19 primitive=(12, true) decoder=12 left=10 right=21 let=98
captured=(11, true) twice=14 primitive=(11, true) decoder=11 left=10 right=21 let=98
OUT
cmp "$artifacts/expected.txt" "$artifacts/interpreted.txt"
cmp "$artifacts/expected.txt" "$artifacts/native.txt"
sha256sum --check "$artifacts/native-inputs.sha256" > "$artifacts/native-input-stability.txt"
sha256sum --check "$artifacts/sources.sha256" > "$artifacts/source-stability.txt"
sha256sum "$artifacts/run" "$artifacts/Main.c" > "$artifacts/outputs.sha256"
echo "PASS: focused proof, interpreter, native and artifact evidence in $artifacts"
