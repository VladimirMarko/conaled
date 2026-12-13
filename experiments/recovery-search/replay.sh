#!/usr/bin/env bash
# From the repository root, after building the fixture imports, use
# lake env bash experiments/recovery-search/replay.sh
set -euo pipefail
src=experiments/recovery-search
out=$(mktemp -d)
echo "Proofs and logs in $out"
flags=(-EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0)
check() {
  local name=$1 path=$2
  cp "$path" "$out/$name.lean"
  lean "${flags[@]}" -R "$out" -o "$out/$name.olean" "$out/$name.lean" >"$out/$name.log" 2>&1 || {
    grep -A10 'error:' "$out/$name.log" || tail "$out/$name.log"
    exit 1
  }
  echo "$name"
  grep -E '^[[:space:]]+(elaboration|type checking) ' "$out/$name.log"
}

(
  export LEAN_PATH="$out:$LEAN_PATH"
  for f in Discovery Rules Controls Generate; do check "$f" "$src/$f.lean"; done
  for f in author host boundary; do check "$f" "$src/$f/Trial.lean"; done
  lean -EhasSorry --run "$src/Generate.lean" "$out/generated" | tee "$out/trace"
)
# The discovery modules are no longer on the Lean path.
check Native experiments/sum-recovery/Native.lean
check Mixed experiments/sum-recovery/Mixed.lean
check Pending "$src/Pending.lean"
check Replay experiments/interpretations/Replay.lean
for f in DerivedNative DerivedMixed DerivedPending Alternative Good; do
  check "$f" "$out/generated/$f.lean"
done
reject() {
  local name=$1 line=$2
  if lean -EhasSorry "$out/generated/$name.lean" >"$out/$name.log" 2>&1; then
    echo "Unexpected acceptance of $name" >&2
    exit 1
  fi
  grep -F "$name.lean:$line:" "$out/$name.log" | grep -F 'error: Type mismatch'
}
reject BadType 1
reject BadLaw 2
echo 'Replay passed including both expected rejections.'
