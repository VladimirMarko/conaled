# Run in the development shell from the repository root.
set -eu
d=experiments/expressions/bindings
lake build Examples.SlotLibrary.Splice Examples.SlotLibrary.Necessary Examples.SlotLibrary.Demand
out=$(mktemp -d)
echo "Evidence in $out"
bash "$d/slots.sh" >"$out/slots.log" 2>&1 || { tail -18 "$out/slots.log"; exit 1; }
inputs=$(sed -n 's/^Evidence in //p' "$out/slots.log")
cp "$inputs/Changes.lean" "$d/SharedCases.lean" "$d/Measure.lean" "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for name in Changes SharedCases Measure; do
    lean -EhasSorry -j1 -o "$name.olean" "./$name.lean" >"$name.log" 2>&1 ||
      { tail -22 "$name.log"; exit 1; }
  done
  lean -EhasSorry -j1 --run Measure.lean
' _ "$out"
