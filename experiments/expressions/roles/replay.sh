#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.FactorLibrary >"$out/build.log" 2>&1 || { tail "$out/build.log"; exit 1; }
cp "$d"/{Summary,Visibility,General}.lean "$out/"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lake env bash -eu -c '
  cd "$1"
  for n in Summary Visibility General;do
    lean -j1 -EhasSorry -o "$n.olean" "$n.lean"
  done
' _ "$out"
python3 -B scripts/forms-project.py check "$d/Client.forms" >"$out/type"
cmp "$out/type" "$d/type"
for info in types:Guess laws:Right wrong:Wrong;do
  route=${info%:*}
  check=${info#*:}
  path="$d/$route/Client.forms"
  outer=$(PYTHONPATH=scripts python3 -B "$d/contract.py" "$d/Client.forms" "$path")
  test "$outer" = upper
  python3 -B scripts/forms-project.py emit "$path" "$out/$route"
  python3 -B scripts/forms-project.py replay "$path" "$out/$route" >"$out/$route.log"
  cp "$d/Intent.lean" "$d/$check.lean" "$out/$route/"
  lake env bash -eu -c '
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    for n in AuthorFile_Client Intent "$2";do
      lean -j1 -EhasSorry -o "$n.olean" "$n.lean"
    done
  ' _ "$out/$route" "$check"
  echo "checked $route $check"
done
bash "$d/controls.sh"
