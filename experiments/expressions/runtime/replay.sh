#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
scope=experiments/expressions/scope
(cd "$d"; sha256sum -c template.sha256) >"$out/template.log"
lean --version >"$out/toolchain"
echo "ff64e5406a712316f0fc4fd07c59a90bd592698b7bf2275f9c42751c1e9db8c1  $scope/words.forms" | sha256sum -c - >>"$out/template.log"
mkdir "$out/reference"
cp "$scope/"{words.forms,Compare.lean,Direct.lean,Run.lean} "$out/reference"
python3 scripts/forms.py emit "$out/reference/words.forms" > "$out/reference/Project.lean"
lake build Examples.ExpressionLibrary Examples.ProjectWords >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log";exit 1; }
lake env bash -eu -s "$out/reference" <<'CHECK'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Project Direct Compare;do
  lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
    { tail -12 "$m.log";exit 1; }
done
sha256sum *.lean *.olean words.forms >manifest.sha256
lean -j1 -EhasSorry --run Run.lean example 0 1 >ordinary
grep -x 'result 01001' ordinary
grep -x 'saved 11' ordinary
CHECK
lake env python3 -B "$d/test.py" "$out"
