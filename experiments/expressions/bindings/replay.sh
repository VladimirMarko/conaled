# Run at the repository root in the development shell.
set -eu
lake build Examples.ExpressionLibrary
d=experiments/expressions/bindings
out=$(mktemp -d)
echo "Evidence in $out"
input() {
  cat "$d/common.forms" "$d/$1.forms" >"$out/$2.forms"
  python3 scripts/forms.py emit "$out/$2.forms" >"$out/$2.lean"
  python3 scripts/forms.py replay "$out/$2.forms" "$out/$2.lean" --explicit >"$out/$2.explicit"
}
input local OneInput
input split TwoInput
cp "$d"/Read*.lean "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in OneInput ReadOne TwoInput ReadTwo; do
    lean -j1 -EhasSorry -o "$n.olean" "./$n.lean" >"$n.log" 2>&1 ||
      { tail -20 "$n.log"; exit 1; }
  done
' _ "$out"
