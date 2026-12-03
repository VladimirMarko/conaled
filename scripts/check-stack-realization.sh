#!/usr/bin/env bash
set -euo pipefail
# Run in the pinned development environment. Only private project outputs and a
# new artifact directory are written; dependency caches are read-only here.
repo=$(cd "$(dirname "$0")/.." && pwd)
cd "$repo"
if [[ $# -gt 1 ]]; then
  echo 'usage: check-stack-realization.sh [new-artifact-directory]' >&2
  exit 2
fi
if [[ $# -eq 1 ]]; then
  mkdir "$1"
  artifacts=$(cd "$1" && pwd)
else
  artifacts=$(mktemp -d /tmp/conaled-stack-realization.XXXXXX)
fi
lake build Examples.StackRealization Examples.ExecutableRealization > "$artifacts/build.txt" 2>&1
{
  git rev-parse HEAD
  lean --version
  sha256sum lean-toolchain lake-manifest.json SquareKit/ExecutableRealization.lean \
    Applications/Stack/{Machine,Realization}.lean Examples/{StackRealization,ExecutableRealization}.lean \
    experiments/stack-realization/*.lean scripts/check-stack-realization.sh
} > "$artifacts/inputs.txt"
lake env lean -EhasSorry experiments/stack-realization/Negative.lean > "$artifacts/negative.txt" 2>&1
lake env lean -EhasSorry --run experiments/stack-realization/Main.lean > "$artifacts/interpreted.txt"
lake env lean -EhasSorry -c "$artifacts/Main.c" experiments/stack-realization/Main.lean
cat > "$artifacts/Modules.lean" <<'LEAN'
import Examples.StackRealization
import Examples.ExecutableRealization
import Lean
run_cmd do
  let e ← Lean.getEnv
  for m in e.header.moduleNames do
    Lean.logInfo m.toString
LEAN
lake env lean "$artifacts/Modules.lean" > "$artifacts/modules.txt"
python3 - "$artifacts" <<'PY'
from pathlib import Path
import concurrent.futures
import hashlib
import json
import shutil
import subprocess
import sys
art = Path(sys.argv[1])
repo = Path.cwd()
roots = [repo / '.lake/build/ir'] + list((repo / '.lake/packages').glob('*/.lake/build/ir'))
source_dir = art / 'c'
source_dir.mkdir()
inputs = {}
sources = []
for mod in (art / 'modules.txt').read_text().splitlines():
    # leanc links the pinned Lean toolchain libraries.
    if mod.split('.')[0] in ('Init', 'Lean', 'Std', 'Lake'):
        continue
    rel = Path(*mod.split('.')).with_suffix('.c')
    found = [p / rel for p in roots if (p / rel).is_file()]
    if len(found) != 1:
        raise RuntimeError(f'Expected one generated C source for {mod}: {found}')
    src = found[0]
    inputs[str(src)] = hashlib.sha256(src.read_bytes()).hexdigest()
    dst = source_dir / (mod + '.c')
    shutil.copyfile(src, dst)
    sources.append(dst)
sources.append(art / 'Main.c')
(art / 'c-inputs.json').write_text(json.dumps(inputs, indent=2) + '\n')
# Build copies of dependency C in the artifact directory, never in the cache.
def compile_one(pair):
    i, src = pair
    obj = art / f'{i}.o'
    result = subprocess.run(['leanc', '-O2', '-c', str(src), '-o', str(obj)],
                            capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(f'{src}: {result.stdout}\n{result.stderr}')
    return obj
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
    objects = list(pool.map(compile_one, enumerate(sources)))
subprocess.run(['leanc', '-O2', '-o', str(art / 'run'), *map(str, objects)], check=True)
native = subprocess.check_output([str(art / 'run')], text=True)
(art / 'native.txt').write_text(native)
expected = (
    'stack=81 indexed=81 composed=42 indexed-composed=42 horizontal=42 vertical=41 decoded=40 evidence=42\n'
    'DUP SWAP PUSH SND INC POP SWAP PUSH POP DUP SWAP PUSH FST SND POP SWAP PUSH SND POP ADD\n'
    'heldout=30,6 indexed-heldout=30,6 tail=17,23,91 square=10\n')
assert native == expected, native
assert (art / 'interpreted.txt').read_text() == expected
selected_modules = ('Applications.Stack.Realization', 'Examples.StackRealization',
                    'SquareKit.ExecutableRealization', 'Examples.ExecutableRealization')
texts = {m: (source_dir / (m + '.c')).read_text() for m in selected_modules}
for mod, text in texts.items():
    for forbidden in ('Erased_out', 'Classical_choose', 'mathematical', 'opaqueDecoder',
                      'incrementModel', 'upperModel', 'lowerModel'):
        assert forbidden not in text, (mod, forbidden)
selected = (
    ('Applications.Stack.Realization', 'StackMachine_compileCode___redArg'),
    ('Examples.StackRealization', 'StackMachine_RealizationExamples_runSelected'),
    ('Examples.StackRealization', 'StackMachine_RealizationExamples_runIndexed'),
    ('Examples.ExecutableRealization', 'SquareKit_ExecutableRealization_Examples_runDecoded'),
    ('SquareKit.ExecutableRealization', 'SquareKit_ExecutableRealization_horizontal___redArg'),
    ('SquareKit.ExecutableRealization', 'SquareKit_ExecutableRealization_vertical___redArg'))
with (art / 'inspection.txt').open('w') as out:
    for mod, suffix in selected:
        matches = []
        for chunk in texts[mod].split('LEAN_EXPORT '):
            first = chunk.split('\n', 1)[0]
            if suffix + '(' not in first or not first.endswith('{'):
                continue
            depth = 0
            for end, char in enumerate(chunk[chunk.index('{'):], chunk.index('{')):
                depth += (char == '{') - (char == '}')
                if depth == 0:
                    matches.append('LEAN_EXPORT ' + chunk[:end + 1] + '\n')
                    break
        assert len(matches) == 1, (mod, suffix, len(matches))
        out.write(matches[0] + '\n')
for src, digest in inputs.items():
    assert hashlib.sha256(Path(src).read_bytes()).hexdigest() == digest, src
outputs = {str(p.relative_to(art)): hashlib.sha256(p.read_bytes()).hexdigest()
           for p in [*sources, art / 'run', art / 'native.txt', art / 'inspection.txt']}
(art / 'outputs.json').write_text(json.dumps(outputs, indent=2) + '\n')
print(native, end='')
print(f'PASS: linked {len(sources)} C sources; selected bodies in inspection.txt')
PY
echo "Artifacts: $artifacts"
