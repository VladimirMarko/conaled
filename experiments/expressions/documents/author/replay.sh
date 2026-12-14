#!/usr/bin/env bash
# Run from the repository root in the development shell.
set -eu
here=$(dirname "$0")
out=$(mktemp -d)
echo "Evidence in $out"
cp "$here"/{edit.forms,Recover.lean,Equivalent.lean,BadLower.lean,ExamplesCheck.lean} "$out/"
cp "$here"/../rows/{Edits,Rows,Express,Stack,Controls}.lean "$out/"
lake build Examples.ExpressionLibrary >"$out/build.log" 2>&1 || {
    tail -30 "$out/build.log"
    exit 1
}
python3 scripts/forms.py emit "$out/edit.forms" >"$out/Authored.lean"
python3 scripts/forms.py replay "$out/edit.forms" "$out/Authored.lean" --explicit \
    >"$out/explicit.log" 2>&1 || {
    grep -m 4 -A 8 'error:' "$out/explicit.log" || tail -20 "$out/explicit.log"
    exit 1
}
lake env bash -eu -c '
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    for m in Authored Edits Rows Express Stack Controls Recover Equivalent BadLower ExamplesCheck; do
        lean -EhasSorry -j1 -o "$m.olean" "./$m.lean" >"$m.log" 2>&1 || {
            grep -m 4 -A 8 "error:" "$m.log" || tail -20 "$m.log"
            exit 1
        }
    done
    cat ExamplesCheck.log
' _ "$out"
