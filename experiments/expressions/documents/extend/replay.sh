# From the development shell at the repository root.
set -eu
lake build SquareKit.GuardedTheory.OperationRelation Examples.ExpressionLibrary
d=experiments/expressions/documents/extend
out=$(mktemp -d)
echo "Evidence in $out"
cp "$d/../rows/"{Edits,Rows,Express,Stack,Controls}.lean "$out/"
cp "$d/../author/"{Recover,Equivalent}.lean "$out/"
cp "$d/"*.lean "$out/"
cat "$d/../author/edit.forms" "$d/../once/doc/"{rules,pack}.forms "$d/expand.forms" >"$out/extended.forms"
python3 scripts/forms.py emit "$out/extended.forms" >"$out/Authored.lean"
python3 scripts/forms.py replay "$out/extended.forms" "$out/Authored.lean" --explicit >"$out/proofs.log"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in Edits Rows Express Stack Controls Authored Recover Equivalent Vocabulary Actions \
      ExtensionRows ProgramChecks Again Boundaries Bridge WideChecks Rebuild Use; do
    lean -EhasSorry -j1 -o "$n.olean" "./$n.lean" >"$n.log" 2>&1 ||
      { tail -20 "$n.log"; exit 1; }
  done
  cat ProgramChecks.log WideChecks.log
' _ "$out"
