#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
cd "$repo"
if [[ $# -gt 1 ]]; then echo 'usage: check.sh [new-artifact-directory]' >&2; exit 2; fi
if [[ $# -eq 1 ]]; then
  mkdir "$1"
  artifacts=$(cd "$1" && pwd)
else
  artifacts=$(mktemp -d /tmp/opencode/closure-code.XXXXXX)
fi
export TMPDIR="$artifacts"
experiment=experiments/closure-code
sha256sum lean-toolchain lake-manifest.json SquareKit/ClosureCode.lean Examples/ClosureCode.lean \
  "$experiment/Main.lean" "$experiment/check.sh" > "$artifacts/sources.sha256"
git rev-parse HEAD > "$artifacts/head.txt"
lean --version > "$artifacts/toolchain.txt"
lake build Examples.ClosureCode | tee "$artifacts/build.txt"
lake env lean -EhasSorry -R "$experiment" -o "$artifacts/Main.olean" -c "$artifacts/Main.c" \
  "$experiment/Main.lean" > "$artifacts/main-compile.txt"
cat > "$artifacts/Audit.lean" <<'LEAN'
import Examples.ClosureCode
import Lean.Util.CollectAxioms
import Lean.DeclarationRange
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let owned := #[`SquareKit.ClosureCode, `Examples.ClosureCode]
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
lake env lean -EhasSorry -R "$experiment" --run "$experiment/Main.lean" 3 4 5 > "$artifacts/interpreted.txt"
lake env lean -EhasSorry -R "$experiment" --run "$experiment/Main.lean" 5 2 7 >> "$artifacts/interpreted.txt"
# Dependency C is read-only. The compiler's objects and executable stay here.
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
            raise RuntimeError(f'Expected one C input for {name}: {choices}')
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
paths = [Path('.lake/build/ir/SquareKit/ClosureCode.c'),
         Path('.lake/build/ir/Examples/ClosureCode.c'), root / 'Main.c']
for path in paths:
    text = path.read_text()
    for forbidden in ('Erased_out', 'Classical_choose', 'RecursiveCarrierComparison_transport(',
                      'ExecutableHigherOrder_chosen(', 'ExecutableHigherOrder_meaning(',
                      'ExecutableHigherOrder_originalPrimitives'):
        assert forbidden not in text, (path, forbidden)
text = paths[0].read_text()
with (root / 'inspection.txt').open('w') as out:
    for suffix in ('execute', 'execute___redArg', 'Value_inspect___redArg', 'inspectCode___redArg'):
        symbol = 'lp_compilingWithSquares_SquareKit_ClosureCode_' + suffix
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
assert 'lean_obj_tag' in (root / 'inspection.txt').read_text()
body = (root / 'inspection.txt').read_text()
for forbidden in ('ClosureCode_Value_decode', 'CategoricalCompiler_run'):
    assert forbidden not in body, forbidden
print('Inspected explicit constructor dispatch and retained interpreter/inspection bodies')
PY
"$artifacts/run" 3 4 5 > "$artifacts/native.txt"
"$artifacts/run" 5 2 7 >> "$artifacts/native.txt"
cmp "$artifacts/interpreted.txt" "$artifacts/native.txt"
python3 - "$artifacts" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
text = (p / 'native.txt').read_text()
assert 'result=28:true lean=28 wrong-order=20 wrong-capture=22' in text
assert 'result=46:true lean=46 wrong-order=38 wrong-capture=42' in text
assert text.count('nested=19 shadow=12 left=10 right=21 let=98 exhausted=none') == 2
assert text.count('creation:steps=1,create=1,apply=0,stored=6,prim=0,tariff=0,depth=1') == 2
assert text.count('closure[env=(((),closure[env=1:true;body=') == 2
PY
for repetition in 1 2 3; do "$artifacts/run" bench 10000; done > "$artifacts/runtime.txt"
python3 - "$artifacts/runtime.txt" <<'PY'
from pathlib import Path
import re, sys
samples = Path(sys.argv[1]).read_text().splitlines()
assert len(samples) == 3
for sample in samples:
    assert re.fullmatch(r'iterations=10000 checksum=1615000 elapsed-ns=\d+', sample), sample
PY
sha256sum --check "$artifacts/native-inputs.sha256" > "$artifacts/native-input-stability.txt"
sha256sum --check "$artifacts/sources.sha256" > "$artifacts/source-stability.txt"
sha256sum "$artifacts/run" "$artifacts/Main.c" > "$artifacts/outputs.sha256"
echo "PASS: focused proofs, audit, interpreter, native, artifact inspection and measurements: $artifacts"
