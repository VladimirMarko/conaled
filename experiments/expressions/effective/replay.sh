#!/usr/bin/env bash
# Use the directory printed by the unchanged runtime/replay.sh on Linux.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
old=$(realpath "$1")
out=$(mktemp -d)
echo "Evidence in $out"
cp "$d/"*.lean "$out/"
lake env bash -eu -s "$out" "$d" "$old" <<'RUN'
out=$1
d=$2
old=$3
python3 -B "$d/trial.py" build "$out" "$old"
python3 -B "$d/trial.py" replay "$out" "$old"
for f in First Next;do
  mkdir "$out/audit-$f"
  cp "$out/$f/"*.olean "$out/audit-$f/"
done
mkdir "$out/entries"
cp "$out/capture/"*.olean "$out/entries/"
cp "$d/pair/Proofs.lean" "$out/entries/"
(
  cd "$out/entries"
  LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -EhasSorry -o Proofs.olean Proofs.lean
)
cd "$out"
export LEAN_PATH="$out:$old/plain:$old/reference:$LEAN_PATH"
for m in Behavior Chain Scoped Tests;do
  lean -j1 -EhasSorry -o "$m.olean" "$m.lean"
done
RUN
