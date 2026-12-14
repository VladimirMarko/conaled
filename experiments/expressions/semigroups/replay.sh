#!/usr/bin/env bash
# Check each project separately. Their generated names overlap.
set -euo pipefail
d=$(dirname "$0")
inputs=("$d/laws.forms" "$d/clients.forms")
case "$*" in
  "") project=Trial; client=Compare ;;
  --mirror) project=Mirror; client=Variation; inputs+=("$d/variation.forms") ;;
  *) echo "usage: bash $0 [--mirror]" >&2; exit 2 ;;
esac
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ExpressionLibrary >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
cp "$d/Direct.lean" "$d/$client.lean" "$out/"
cat "${inputs[@]}" >"$out/$project.forms"
python3 scripts/forms.py emit "$out/$project.forms" >"$out/$project.lean"
python3 scripts/forms.py replay "$out/$project.forms" "$out/$project.lean" --explicit >"$out/explicit.log" 2>&1 ||
  { grep -m 3 -A 8 error: "$out/explicit.log" || tail -20 "$out/explicit.log"; exit 1; }
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in Direct "$2" "$3"; do
    lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
      { grep -m 3 -A 8 error: "$n.log" || tail -20 "$n.log"; exit 1; }
  done
  cat "$3.log"
' _ "$out" "$project" "$client"
if [[ $client == Compare ]]; then
  grep -Fxq 'none' "$out/Compare.log"
  grep -Fxq 'some ([false, true, false], [false, false, true])' "$out/Compare.log"
  grep -Fxq 'some ([false, true, false, false, true], [false, true, false, false, true, false])' "$out/Compare.log"
else
  grep -Fxq '[false, true, false, false, true]' "$out/Variation.log"
  grep -Fxq '[true, false, false, true, false]' "$out/Variation.log"
  grep -Fxq 'true' "$out/Variation.log"
fi
