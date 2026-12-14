#!/usr/bin/env bash
# From the repository root. Keep the printed directory for proof inspection.
set -euo pipefail
d=$(dirname "$0")
log=$(mktemp)
trap 'rm -f "$log"' EXIT
bash "$d/run.sh" example 0 1 | tee "$log"
grep -qx 'result 01001' "$log"
grep -qx 'saved 11' "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -d "$out"

# Inspect both compositions in the printed proofs.
grep -Fq 'SquareKit.Author.transfer user_language' "$out/explicit.log"
grep -Fq 'SquareKit.Author.executes SquareKit.Author.Word' "$out/explicit.log"
grep -Fq 'user_verified user_example' "$out/explicit.log"

# A corrupted translation and an unchanged translation of edited input
# both fail the byte comparison before Lean runs.
sed 's/user_localLaw/user_otherLaw/g' "$out/Project.lean" >"$out/wrong.lean"
stale() {
  if python3 scripts/forms.py replay "$1" "$2" >"$3" 2>&1; then exit 1; fi
  grep -qx 'stale translation' "$3"
}
stale "$out/words.forms" "$out/wrong.lean" "$out/wrong.log"
cp "$out/words.forms" "$out/moved.forms"
echo >>"$out/moved.forms"
stale "$out/moved.forms" "$out/Project.lean" "$out/stale.log"

# Exercise a depth error in a private project copy. The printed line
# should be the declaration, independent of generated Lean line numbers.
mkdir "$out/edit"
cp "$d"/{Direct.lean,Compare.lean,Run.lean,run.sh} "$out/edit/"
sed 's/u (outer (More Letter) t)/u t/' "$d/words.forms" >"$out/edit/words.forms"
if bash "$out/edit/run.sh" example 0 1 >"$out/depth.log" 2>&1; then exit 1; fi
grep -E '^words.forms:[0-9]+: \(def finish ' "$out/depth.log"
grep -q 'Application type mismatch' "$out/depth.log"

# A legal but wrong slot passes the general theorem. The independent
# expected formula in checked must still reject it.
sed 's/u (outer (More Letter) t)/u u/' "$d/words.forms" >"$out/edit/words.forms"
if bash "$out/edit/run.sh" example 0 1 >"$out/capture.log" 2>&1; then exit 1; fi
grep -E '^words.forms:[0-9]+: \(prove checked ' "$out/capture.log"
cp "$d/words.forms" "$out/edit/"
bash "$out/edit/run.sh" example - 1 > "$out/restored.log"
grep -qx 'result 11' "$out/restored.log"
grep -qx 'saved 11' "$out/restored.log"

cp "$d"/{higher.forms,HigherCheck.lean} "$out/"
python3 scripts/forms.py emit "$out/higher.forms" >"$out/Higher.lean"
python3 scripts/forms.py replay "$out/higher.forms" "$out/Higher.lean" --explicit >"$out/higher.log"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for name in Higher HigherCheck Run; do
    lean -EhasSorry -j1 -o "$name.olean" "./$name.lean" >"$name.log" 2>&1 ||
      { tail -20 "$name.log"; exit 1; }
  done
  if lean -EhasSorry -j1 --run Run.lean example 2 0 >bad.log 2>&1; then exit 1; fi
  grep -q "expected example" bad.log
' _ "$out"
