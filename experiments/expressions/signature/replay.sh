#!/usr/bin/env bash
set -euo pipefail
src=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
cp scripts/{forms.py,forms-project.py} "$src"/../focused/{focus.py,feedback.py,Elim.forms} "$out/"
cp "$src"/../fresh/kit/Starter.lean "$src"/*.py "$src"/*.forms "$src/Meaning.lean" "$out/"
lake env bash -eu -s "$out" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -EhasSorry -o Starter.olean Starter.lean
mkdir earlier
cp Elim.forms earlier/
(
 cd earlier
 export PYTHONPATH=..
 if python3 -B ../focus.py Elim.forms failure >summary;then exit 1;else test "$?" = 1;fi
 python3 -B ../test_near.py
)
if python3 -B focus.py Exercise.forms failure >focus; then exit 1; else test "$?" = 1; fi
python3 -B feedback.py failure >full
if python3 -B near.py failure >auto; then exit 1; else test "$?" = 1; fi
cat >Local.forms <<'CASE'
(use Small Truth)
(def bad ((same (all ((P Truth)) Small)) (A Small)) Small (same A))
(use same)
(def genuine ((A Small)) Truth (same A A A))
CASE
if python3 -B focus.py Local.forms localfail >summary;then exit 1;else test "$?" = 1;fi
python3 -B check_capture.py
wc -c full focus auto
sed 's/left step seed trail/left step trail seed/' Expected.forms >Swapped.forms
for name in Full Focus Auto Expected Swapped;do
 python3 -B contract.py Exercise.forms "$name.forms"
 python3 -B focus.py "$name.forms" "$name"
 cp "$name/AuthorFile_$name.lean" .
 lean -j1 -EhasSorry -o "AuthorFile_$name.olean" "AuthorFile_$name.lean"
done
lean -j1 -EhasSorry -o Meaning.olean Meaning.lean
RUN
