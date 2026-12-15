#!/usr/bin/env bash
# From the repository root in the development shell.
set -euo pipefail
d=$(dirname "$0")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ExpressionLibrary Examples.ProjectWords >"$out/build.log" 2>&1 || { tail -20 "$out/build.log"; exit 1; }
cp "$d"/{words.forms,Direct.lean,Compare.lean,Run.lean} "$out/"
python3 scripts/forms.py emit "$out/words.forms" >"$out/Project.lean"
python3 scripts/forms.py replay "$out/words.forms" "$out/Project.lean" --explicit >"$out/explicit.log" 2>&1 ||
  {
    # Map the first generated error to the enclosing author declaration.
    line=$(sed -n 's/^<stdin>:\([0-9]*\):[0-9]*: error:.*/\1/p' "$out/explicit.log" | head -1 || true)
    if [[ -n $line ]]; then
      source_line=$(awk -v end="$line" 'NR<=end && /^-- source line /{n=$4} END{print n}' "$out/Project.lean")
      if [[ -n $source_line ]]; then
        echo "words.forms:$source_line: $(sed -n "${source_line}p" "$out/words.forms")" >&2
      fi
    fi
    grep -m 3 -A 8 error: "$out/explicit.log" >&2 || tail -20 "$out/explicit.log" >&2
    exit 1
  }
lake env bash -eu -c '
  cd "$1"
  shift
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for name in Project Direct Compare; do
    lean -EhasSorry -j1 -o "$name.olean" "./$name.lean" >"$name.log" 2>&1 ||
      { grep -m 3 -A 8 error: "$name.log" || tail -20 "$name.log"; exit 1; }
  done
  lean -EhasSorry -j1 --run Run.lean "$@"
' _ "$out" "$@"
