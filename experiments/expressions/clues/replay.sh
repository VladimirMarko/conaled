#!/usr/bin/env bash
# Supply the absolute output of finite/replay.sh.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$(realpath "$1")
test -f "$base/Bits.olean"
out=$(mktemp -d)
echo "Clue evidence in $out"
lake build Mathlib.Data.Nat.Periodic >"$out/build.log" 2>&1 || { tail -12 "$out/build.log"; exit 1; }
cp "$d/"*.lean "$out/"
lake env bash -eu -s "$out" "$base" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$LEAN_PATH"
for f in Scan Resume Prefix Bound Charge Logic TrialScan;do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean" >"$f.log" 2>&1 || { tail -16 "$f.log";exit 1; }
  cat "$f.log"
done
if grep -F 'Classical.choice' ./*.log;then exit 1;fi
RUN
