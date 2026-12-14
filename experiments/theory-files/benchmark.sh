#!/usr/bin/env bash
# After lake build Examples.FactoredQuery, run with lake env bash from the root.
set -euo pipefail
out=$(mktemp -d)
echo "Proofs and logs in $out"
cp experiments/theory-files/GenerateBench.lean "$out"
cd "$out"
export LEAN_PATH="$out:$LEAN_PATH"
flags=(-EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0)

check() {
  local name=$1
  lean "${flags[@]}" -o "$name.olean" "$name.lean" >"$name.log" 2>&1 || {
    grep -A10 ': error' "$name.log" || tail "$name.log"
    exit 1
  }
}
check GenerateBench
lean -EhasSorry --run GenerateBench.lean "$out"
for n in 2 4 6 8; do
  for route in Direct Derived Supplied ExactDirect ExactDerived ExactSupplied; do
    name=$route$n
    bytes=$(wc -c <"$name.lean")
    sed "s/checked/checked$name/" >>"$name.lean" <<'LEAN'

run_cmd do
  let .thmInfo t ← Lean.getConstInfo ``checked | throwError "missing theorem"
  let mut total := 0
  let mut count := 0
  for (_, info) in (← Lean.getEnv).constants.map₂ do
    if let .thmInfo h := info then
      total := total + (← h.type.numObjs) + (← h.value.numObjs)
      count := count + 1
  unless count == 2 do throwError "expected the theorem and its decision proof"
  Lean.logInfo m!"nodes {← t.value.numObjs} combined {total}"
LEAN
    check "$name"
    nodes=$(grep '^nodes ' "$name.log")
    echo "$name $bytes bytes $nodes"
    grep -E '^[[:space:]]+(elaboration|type checking) ' "$name.log"
  done
done
