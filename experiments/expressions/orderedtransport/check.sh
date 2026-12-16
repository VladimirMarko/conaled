#!/usr/bin/env bash
# Run from a fresh directory containing the built support and reader files.
set -euo pipefail
folder=$(realpath "$1")
mode=$2
answer=$(realpath "$3")
order=$4
position=$5
export LEAN_PATH="$PWD:$LEAN_PATH"
python3 -B read.py "$folder" "$mode" "$answer" "$order" "$position" >Replay.lean
sed '/^private theorem accepted/,$d; /^import Candidate/d' Replay.lean >Diagnosis.lean
cat >>Diagnosis.lean <<'LEAN'
#eval IO.println (diagnosis.getD "matched")
end Transfer
LEAN
message=$(lean -j1 -EhasSorry Diagnosis.lean)
if test "$message" != matched;then
  echo "$message" >&2
  exit 1
fi
cat "$folder/$mode/starter" "$answer" >"Input.$mode"
python3 -B surface.py "Input.$mode" Candidate.lean >calls
for n in Candidate Replay; do
  lean -j1 -EhasSorry -o "$n.olean" "$n.lean"
done
echo accepted
