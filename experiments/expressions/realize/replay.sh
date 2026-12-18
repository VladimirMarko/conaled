#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
bash "$here/../adequacy/replay.sh" >"$out/adequacy.log" 2>&1 ||
  { tail -15 "$out/adequacy.log"; exit 1; }
prev=$(sed -n '1s/^Evidence in //p' "$out/adequacy.log")
base=$(sed -n '1s/^Evidence in //p' "$prev/words.log")
lake build Examples.JointChoices >"$out/build" 2>&1 ||
  { tail -15 "$out/build"; exit 1; }
cp "$here"/*.{lean,py,json} "$out/"
mkdir "$out/scripts"
cp scripts/project_sources.py "$out/scripts/"
sed '1s/^import SquareApplications$/import Probes\nimport SelectSize/' ProofAudit.lean >"$out/ProofAudit.lean"
lake env bash -eu -s "$out" "$prev" "$base" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$3:$LEAN_PATH"
build() {
  lean -j2 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { head -20 "$1.log"; exit 1; }
}
for mod in PacketRoute SizeRoute Meeting Probes SelectSize ProofAudit; do build "$mod"; done
grep -F '5 project modules.' ProofAudit.log
grep -F 'Proof audit PASSED' ProofAudit.log
cat Probes.log
solve() { python3 discover.py "$@"; }
# Start at the target. Preserve the shared count choice across separate processes.
lean -j2 --run SelectSize.lean 5 1 raw 3 >raw.row
lean -j2 --run SelectSize.lean 5 1 project 3 >checkpoint.row
test "$(cat raw.row)" = remote
test "$(cat checkpoint.row)" = saved
# Start at the reader. Leave the expression and its evidence open.
solve request.json --save base.json
solve base.json --fuel 0 | grep 'unknown within'
solve base.json --strategy repeat --fuel 12 | grep 'unknown wiring, distinct 1'
solve base.json --output Auto.lean
solve base.json --term +ab --row direct --output Given.lean
solve base.json --row "$(cat raw.row)" --output Joined.lean
cmp Auto.lean Joined.lean
solve transfer.json --save edit.json
solve edit.json --fuel 2 | grep 'unknown within'
solve edit.json --row "$(cat checkpoint.row)" --output Edited.lean
solve edit.json --output Independent.lean
cmp Independent.lean Edited.lean
# Fix one side at a time and replay the two wrong joins.
solve edit.json --row remote --term +ca --output WrongReader.lean
solve edit.json --row saved --term +ab --output WrongOrder.lean
python3 - <<'PY'
import json
from pathlib import Path
s = json.loads(Path("edit.json").read_text())
Path("tight.json").write_text(json.dumps(dict(s, calls=0)))
Path("loss.json").write_text(json.dumps(dict(s, view="length-only-input")))
Path("free.json").write_text(json.dumps(dict(s, pattern="?")))
PY
solve tight.json | grep 'excluded within'
solve loss.json | grep 'impossible for fields'
solve free.json --output Free.lean
# Replay from source in another directory without any planner file or object.
mkdir checked
cp PacketRoute.lean SizeRoute.lean Meeting.lean Probes.lean checked/
cd checked
export LEAN_PATH="$PWD:${LEAN_PATH#*:}"
for mod in PacketRoute SizeRoute Meeting Probes; do build "$mod"; done
for mod in WrongOrder WrongReader; do
  cp "../$mod.lean" .
  if lean -j2 -EhasSorry "$mod.lean" >"$mod.rejected" 2>&1; then exit 1; fi
  grep -F 'is false' "$mod.rejected"
  case $mod in
    WrongOrder) grep -F "keys (decode backward" "$mod.rejected" ;;
    WrongReader) grep -F "Within {" "$mod.rejected" ;;
  esac
  mv "$mod.lean" "$mod.rejected-source"
done
for mod in Auto Given Joined Edited Independent Free; do
  case $mod in
    Auto|Given|Joined) goal='false forward ⟨5,1,some .raw⟩'; word='[false, false, true, true]' ;;
    *) goal='true backward ⟨5,1,some .project⟩'; word='[true, false, true, false]' ;;
  esac
  { echo 'import Probes'
    sed "1a namespace Generated$mod" "../$mod.lean"
    echo "def pinned : Solution $goal := answer"
    echo '#eval display pinned'
    echo "end Generated$mod"
  } >"$mod.lean"
  build "$mod"
  grep -F "($word, 4," "$mod.log"
done
mkdir scripts
cp ../scripts/project_sources.py scripts/
{ printf 'import %s\n' Auto Given Joined Edited Independent Free
  tail -n+3 ../ProofAudit.lean
} >ProofAudit.lean
build ProofAudit
grep -F '10 project modules.' ProofAudit.log
grep -F 'Proof audit PASSED' ProofAudit.log
RUN
