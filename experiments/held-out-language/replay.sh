#!/usr/bin/env bash
# Run from the repository root with lake env bash.
set -euo pipefail
src=experiments/held-out-language
out=$(mktemp -d)
echo "Proofs and logs in $out"
cp "$src"/author/{Trial,Search,Replay}.lean "$src/Comparison.lean" "$out/"
cp "$src/direct/Trial.lean" "$out/Direct.lean"
cp "$src/contract/Trial.lean" "$out/Contract.lean"
cp "$src/author/probes/Whole.lean.fail" "$out/Whole.lean"
cp experiments/recovery-search/Discovery.lean "$out/"
cd "$out"
export LEAN_PATH="$out:$LEAN_PATH"

check() {
  local name=$1
  lean -EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0 \
    -o "$name.olean" "$name.lean" >"$name.log" 2>&1 || {
    grep -A8 'error:' "$name.log" || tail "$name.log"
    exit 1
  }
  echo "$name"
  grep -E '^[[:space:]]+(elaboration|type checking) ' "$name.log"
}

# No Discovery or Search module exists on the new path during replay.
for name in Trial Direct Contract Replay Comparison; do check "$name"; done
if lean -EhasSorry Whole.lean >Whole.log 2>&1; then
  echo 'Unexpected acceptance of a single choice as a draft' >&2
  exit 1
fi
grep -F 'error: Type mismatch' Whole.log
grep -F 'u.observe x' Whole.log

check Discovery
check Search
lean -EhasSorry Search.lean > generated.txt
grep -Fx "  $(cat generated.txt)" Replay.lean
