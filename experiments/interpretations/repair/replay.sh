#!/usr/bin/env bash
# From the repository root after building Examples.ProofProposals Examples.SharedReplay and Examples.CharacterSource.
set -euo pipefail
out=$(mktemp -d)
echo "Evidence in $out"
cat experiments/interpretations/sharing/{source,routes,target,models,alternate}.rows > "$out/base"
sed 's/^law fixedBack$/law fixedAgain/' "$out/base" > "$out/draft"
sed '0,/^send twiceBack fixedBack$/s/^send twiceBack fixedBack$/send twiceBack fixedAgain/' \
  "$out/draft" > "$out/manual"

for mode in check repair regenerate; do
  book=draft
  if [[ $mode == check ]]; then book=manual; fi
  echo "$mode"
  time lake env lean --run scripts/Repair.lean "$mode" "$out/base" "$out/$book" 8 \
    forward move goal test reverse move goal test > "$out/$mode" 2> "$out/$mode.report"
done
cmp "$out/manual" "$out/check"
cmp "$out/manual" "$out/repair"
grep -Fx 'second spinBack flipBack -> alternate' "$out/regenerate.report"
wc -lc "$out"/{base,draft,manual,repair,regenerate}

echo 'Emit both claims'
time lake env lean --run scripts/Shared.lean "$out/repair" -- emit \
  forward move goal test flipBack:stopped 0:0:0:2:2:2:1:1:1 \
  reverse move goal test fixedAgain:stopped 0:0:0:1:1:1:2:2:2 > "$out/Lines.lean"
echo 'Inline character proof'
time lake env lean --run scripts/Derive.lean prepare-characters theory "$out/manual" > "$out/Chars.lean"
{
  echo 'import Examples.SharedReplay'
  cat "$out/Chars.lean"
  cat <<'LEAN'
open SquareKit.FiniteTheory.Shared
def input := include_str "repair"
def inputs := [input]
def tokens := PreparedTheory.data
theorem readInputs : inputs.flatMap rows = tokens := by
  simp only [inputs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact PreparedTheory.current input (by literal_text)
LEAN
  sed -n '/^namespace Case0$/,$ {
    s/verify readInputs/@verify inputs tokens selected answer readInputs/
    p
  }' "$out/Lines.lean"
} > "$out/Checked.lean"
test "$(grep -c '^theorem replay : Evidence' "$out/Checked.lean")" = 2
wc -lc "$out/Checked.lean"
echo 'Kernel replay'
time lake env bash -eu -c 'cd "$1"; lean -EhasSorry -j1 -o Checked.olean ./Checked.lean' _ "$out"

# Leave the positive example intact, even when the control fails.
lake env bash -eu -c '
  cd "$1"
  trap "cp manual repair" EXIT
  printf "\n" >> repair
  if lean -EhasSorry -j1 ./Checked.lean > negative.log 2>&1; then
    echo "Accepted stale certificate" >&2
    exit 1
  fi
  grep -m1 "string literal does not match" negative.log
' _ "$out"
