# Invoked by replay.sh with Lake's environment.
set -eu
out=$1
build() (
  cd "$1"
  export LEAN_PATH="$PWD:$PWD/..:$LEAN_PATH"
  shift
  for n; do
    lean -EhasSorry -j1 -Dpp.explicit=true -Dpp.proofs=true -o "$n.olean" "./$n.lean" >"$n.log" 2>&1 ||
      { tail -24 "$n.log"; exit 1; }
  done
  echo "Checked $PWD $*"
)
build "$out/doc" Edits Rows Express Stack Controls
build "$out/style" Styles ObserveStyle StyleCode AcrossStyle Reachable StyleControls
for folder in "$out"/doc/*/; do
  mods=(Authored Recover Equivalent Intent)
  if test -f "$folder/Check.lean"; then mods+=(Check); fi
  if test -f "$folder/Fallback.lean"; then mods+=(Fallback); fi
  build "$folder" "${mods[@]}"
done
for folder in "$out"/style/*/; do
  build "$folder" Styled LinkStyle Intent
done
