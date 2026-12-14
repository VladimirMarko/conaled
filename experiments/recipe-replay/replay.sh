#!/usr/bin/env bash
# After lake build Examples.CursorLayouts, run with lake env bash from the root.
set -euo pipefail
src=experiments/recipe-replay
out=$(mktemp -d)
echo "Proofs and logs in $out"
mkdir "$out/search"
cp experiments/recovery-search/Discovery.lean "$src/Generate.lean" "$out/search"
cp experiments/recovery-search/boundary/Trial.lean "$out/search/Boundary.lean"
cp "$src"/{Request,Direct,Typed,Check}.lean "$out"
cd "$out"

check() {
  local name=$1
  lean -EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0 \
    -o "$name.olean" "$name.lean" >"$name.log" 2>&1 || {
    grep -A10 'error' "$name.log" || tail "$name.log"
    exit 1
  }
  echo "$name"
  grep -E '^[[:space:]]+(elaboration|type checking) ' "$name.log"
}
(
  cd search
  export LEAN_PATH="$PWD:$LEAN_PATH"
  check Discovery
  check Boundary
  check Generate
  time lean -EhasSorry --run Generate.lean "$out"
)

# Neither Discovery nor Generate is on this path.
export LEAN_PATH="$out:$LEAN_PATH"
for name in Request Direct Typed Submitted Check; do check "$name"; done
grep '^Submission\.' Check.log

reject() {
  local name=$1 line=$2
  if lean -EhasSorry "$name.lean" >"$name.log" 2>&1; then
    echo "Unexpected acceptance of $name" >&2
    exit 1
  fi
  grep -F "$name.lean:$line:" "$name.log" | grep -F 'error: Type mismatch'
}

# Same boundary probes as the recovery experiment.
for pair in Invalid:Nat.succ Projection:Prod.snd Good:Prod.fst; do
  printf 'def candidate : Nat × Nat → Nat := %s\nexample (x y : Nat) : candidate (x, y) = x := rfl\n' \
    "${pair#*:}" >"${pair%:*}.lean"
done
reject Invalid 1
reject Projection 2
check Good
reject WrongInput 5
grep -F 'AtLayout sample l' WrongInput.log

# Replace just the proof witness in the original with an equivalent one.
# Elaboration must succeed and the unchanged checker must then fail.
mkdir altered
sed '/^theorem original /s/ admissible / (id admissible) /' Submitted.lean >altered/Submitted.lean
cp Check.lean altered/
cd altered
export LEAN_PATH="$PWD:$LEAN_PATH"
check Submitted
if lean -EhasSorry Check.lean >Check.log 2>&1; then
  echo 'Unexpected acceptance of the altered witness' >&2
  exit 1
fi
grep -F 'Submission.original: expected exact, found body' Check.log
