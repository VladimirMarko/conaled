# Run from the repository root in the development shell.
set -eu
lake build SquareKit.FirstOrderComparison Applications.Stack.PrimitiveCalls \
  SquareKit.ClosurePersistence Compiler
d=experiments/expressions/histories
out=$(mktemp -d)
echo "Evidence in $out"
cp "$d/alternatives/Branches.lean" "$d/compiler"/*.lean "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Branches Specialize Hiding Closures OpenRuns Expansion RunControl \
      Origin Reuse Bound Inversion Work ClosureWork Invocation CompareWork; do
    lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
  done
' _ "$out"
