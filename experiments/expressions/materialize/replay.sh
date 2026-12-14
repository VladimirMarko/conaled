#!/usr/bin/env bash
# From the repository root. Use trusted local inputs and a fresh directory.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
mkdir "$out/ref" "$out/main"
cp "$d/../correspondence"/{Source,Reader}.lean "$d"/{Capture,Base,Visible}.lean "$out/ref/"
cp "$d/../scope/words.forms" "$out/ref/evidence.forms"
cp "$d/../correspondence/Client.lean" "$d"/{Live,Validation,Evidence,Selection,Receipt,Use,Stages}.lean "$out/main/"
cp "$out/ref/evidence.forms" "$out/main/"
cp "$d/../scope/words.forms" "$out/main/input.forms"
time python3 scripts/forms.py emit "$out/main/input.forms" >"$out/main/Project.lean"
printf 'import Reader\ndef selected : AuthorSource.Variant := .once\n' >"$out/main/Choice.lean"

lake build Examples.ExpressionLibrary Examples.CharacterSource SquareKit.Internal.GraphArtifactEquality \
  >"$out/build.log" 2>&1 || { tail -20 "$out/build.log"; exit 1; }
lake env bash -eu -s "$out" <<'RUN'
out=$1
compile() {
  lean -EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0 -o "$1.olean" "./$1.lean" \
    >"$1.log" 2>&1 || { grep -m 3 -A 8 error: "$1.log" || tail -10 "$1.log"; exit 1; }
  grep -E '^[[:space:]]+type checking|depends on axioms' "$1.log" | tail -2
}
cd "$out/ref"
export LEAN_PATH="$PWD:$LEAN_PATH"
for n in Source Reader Capture Base Visible; do echo "$n"; time compile "$n"; done
cd "$out/main"
export LEAN_PATH="$PWD:$LEAN_PATH"
for n in Project Choice Client Live Evidence Validation Selection Receipt Use Stages; do
  echo "$n"
  time compile "$n"
done
grep -F "'closed' depends on axioms" Receipt.log
wc -c *.olean
RUN
