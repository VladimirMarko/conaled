#!/usr/bin/env bash
# From the repository root, in the project shell.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ExpressionLibrary SquareKit.Internal.GraphArtifactEquality \
  SquareKit.Internal.CoreSymbols >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
mkdir "$out/support"
cp "$d/../correspondence"/{Source,Reader}.lean "$d/../reuse"/{Choice,Inspect,Suggest}.lean \
  "$d/../auxiliary/Expand.lean" "$d/../universe/Check.lean" "$d"/*.lean \
  "$d/../reuse/assist.py" "$d/../omit"/{omit,verify}.py scripts/forms.py "$out/support/"
export PYTHONPATH="$out/support"
python3 "$d/../omit/cases.py" "$d/.." "$out/cases" >"$out/cases.log"
lake env bash -eu -c '
  d=$1
  out=$2
  cd "$out/support"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in Source Reader Choice Inspect Suggest Expand Check Path LevelPath Requests Examine Compare; do
    lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
      { tail -16 "$n.log"; exit 1; }
  done
  for name in change loose; do
    python3 omit.py "$out/cases/$name-guess.forms" --offer "$out/$name"
  done
  python3 omit.py "$d/../omit/transfer/via.forms" --offer "$out/via"
  python3 "$d/edits.py" "$d/../omit/transfer/ordinary.forms" "$out"
  wc -c "$out"/{mask,exact}.forms "$out"/{via,change,loose}/draft.forms
  lean -j1 -EhasSorry --run Compare.lean "$out"
  bash "$d/controls.sh" "$out"
' _ "$d" "$out"
