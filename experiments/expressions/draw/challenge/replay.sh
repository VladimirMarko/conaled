#!/usr/bin/env bash
# Run after the baseline replay, passing its printed output directory.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Challenge evidence in $out"
base=$(realpath "$1")
test -f "$base/base/Ordinary.olean"
(cd "$d/.." && sha256sum -c frozen.sha256)
cp "$d/ordinary/"*.lean "$d/setter/Reference.lean" "$d/"*.lean "$out/"
lake env bash -eu -s "$d" "$out" "$base" <<'RUN'
d=$1
out=$2
base=$3
export LEAN_PATH="$out:$base/base:$LEAN_PATH"
build() (
  cd "$out"
  for f in "$@";do
    lean -j1 -EhasSorry -o "$f.olean" "$f.lean" >"$f.log" 2>&1 ||
      { tail -20 "$f.log"; exit 1; }
  done
)
build Reference Reply Postcard PostcardChecks PostcardMain FromDirect
lean -j1 -EhasSorry --run scripts/InspectEntry.lean "$d/ordinary/postcard.expected" \
  Postcard SingleDraw.Postcard.entry_postcard
cp "$d/../"*.forms "$d/forms/"*.forms "$out/"
src="$out/Postcard.forms"
python3 scripts/forms-project.py emit "$src" "$out/emitted"
python3 scripts/forms-project.py replay "$src" "$out/emitted" >"$out/checked"
python3 scripts/forms-project.py inspect "$src" "$d/forms/postcard.expected"
python3 scripts/forms-project.py run "$src" postcard 10 01 01001 >"$out/via-cli"
cp -r "$out/emitted" "$out/stale"
cp "$base/translation/AuthorFile_Draw.lean" "$out/stale/AuthorFile_Postcard.lean"
if python3 scripts/forms-project.py replay "$src" "$out/stale" >"$out/rejected" 2>&1;then exit 1;fi
grep -F "stale translation" "$out/rejected"
cmp "$out/emitted/AuthorFile_TapeExample.lean" "$base/translation/AuthorFile_TapeExample.lean"
cp "$out/emitted/"*.lean "$out/"
export LEAN_PATH="$base/translation:$LEAN_PATH"
build AuthorFile_Imprint AuthorFile_Legacy AuthorFile_Postcard Agreement
# Test both selected installations on the same request sequence.
cat >"$out/expected" <<'TEXT'
word 001010, tape 1, saved 11
word 1011010001, tape 01, saved 11
word 0011, tape -, saved 11
exhausted, saved 11
TEXT
for args in '- 10 0011' '10 01 01001' '- - 101' '1 0 10'; do
  read -r -a words <<<"$args"
  lean -j1 -EhasSorry --run "$out/PostcardMain.lean" postcard "${words[@]}" >>"$out/direct"
  lean -j1 -EhasSorry --run "$out/ProjectRun.lean" "${words[@]}" >>"$out/project"
done
diff -u "$out/expected" "$out/direct"
diff -u "$out/expected" "$out/project"
cat "$out/project"
sed -n '2p' "$out/expected" | diff -u - "$out/via-cli"
RUN
