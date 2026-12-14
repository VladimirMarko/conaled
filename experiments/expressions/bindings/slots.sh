# Run at the repository root in the development shell.
set -eu
lake build Examples.ExpressionLibrary
d=experiments/expressions/bindings
out=$(mktemp -d)
echo "Evidence in $out"
cat "$d"/{common,split,trial}.forms >"$out/Changes.forms"
cat "$d"/{common,local}.forms >"$out/SingleInput.forms"
for n in Changes SingleInput; do
  python3 scripts/forms.py emit "$out/$n.forms" >"$out/$n.lean"
  python3 scripts/forms.py replay "$out/$n.forms" "$out/$n.lean" --explicit >"$out/$n.explicit"
done
cp "$d"/{Compare,Details}.lean "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in Changes Details SingleInput Compare; do
    lean -EhasSorry -j1 -Dpp.proofs=true -Dpp.explicit=true -o "$n.olean" "./$n.lean" >"$n.log" 2>&1 ||
      { tail -22 "$n.log"; exit 1; }
  done
  cat Details.log
' _ "$out"
