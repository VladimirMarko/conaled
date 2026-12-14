#!/usr/bin/env bash
# Mutate the common handler in a copy of the project.
set -eu
here=$(dirname "$0")
testdir=$(mktemp -d)
echo "Mutation in $testdir"
mkdir "$testdir/author"
cp "$here"/*.{lean,forms,sh} "$testdir/author/"
cp -R "$here/../rows" "$testdir/rows"
sed -i 's/(get A d i) (get A d i)/(get A d red) (get A d red)/' "$testdir/author/edit.forms"
if bash "$testdir/author/replay.sh" >"$testdir/result" 2>&1; then
    echo "Expected rejection of copy from the body" >&2
    exit 1
fi
grep -F 'Recover.lean:' "$testdir/result"
grep -F 'Edit.copy Field.body' "$testdir/result"
