#!/usr/bin/env bash
set -euo pipefail
src=$(realpath "$(dirname "$0")")
prev="$src/../matched"
root=$(mktemp -d)
echo "Evidence in $root"
cp "$src"/*.lean "$src"/../dialects/{Root.lean,surface.py} "$src"/{read.py,check.sh,Replay.lean.in} "$prev/spine.py" "$root"
lake env bash -eu -s "$root" "$prev" "$src" <<'RUN'
cd "$1"
prev=$2
src=$3
export LEAN_PATH="$PWD:$LEAN_PATH"
for n in Root Route Resolve Review Position First Loops Trial; do
  lean -j1 -EhasSorry -o "$n.olean" "$n.lean"
done
check() (
  mkdir "$1"
  cd "$1"
  cp ../{read.py,check.sh,surface.py,spine.py,Replay.lean.in} .
  shift
  bash check.sh "$prev" "$@"
)
for mode in slean alike; do
  for stage in first second;do
    name="$stage-$mode"
    order=$(tr -d ' ' <"$prev/$stage/path")
    check "$name" "$mode" "$prev/runs/$stage/$mode/1/answer" "$order" 4
    cmp "$name/Candidate.lean" "$prev/runs/$stage/$mode/1/Candidate.lean"
  done
  original="$prev/runs/first/$mode/1/answer"
  if check "swapped-$mode" "$mode" "$original" "$order" 4 >swap 2>&1;then exit 1;fi
  grep -F 'step 2,' swap
  sed 's/v t s (/transport B s (transport B t (/; $s/$/)/' "$original" >altered
  if check "moved-$mode" "$mode" "$PWD/altered" psttsstqr 4 >group 2>&1;then exit 1;fi
  grep -F 'step 4, expected start of v on t, found no call starts here' group
  check "other-$mode" "$mode" "$PWD/altered" psttsstqr 1
done
# Independent transfer. Preserve submitted groupings outside the marked call.
mkdir transfer
cp "$prev"/{grade.py,compile.py,*.sig} .
cp -r "$prev/lean" .
cp "$src/pin.py" .
cp "$src"/transfer/{path,position,order} transfer/
python3 -B - <<'PY'
from pathlib import Path
d = Path("transfer")
groups = (d / "path").read_text().split()
mark, = [i for i, g in enumerate(groups) if len(g) == 2]
if "".join(groups) != (d / "order").read_text() or mark + 1 != int((d / "position").read_text()):
    raise SystemExit("the order and selected position must agree with the setter's path")
PY
python3 -B compile.py transfer
cp Root.olean surface.py transfer/
(cd transfer; lean -j1 -EhasSorry -o Gold.olean Gold.lean)
for mode in lean slean assist;do
  syntax=$mode
  if test "$mode" = assist;then syntax=slean;fi
  for sample in "$src/transfer/$mode"/submit-*;do
    label="$mode-$(basename "$sample")"
    mkdir "$label" "$label-attempt"
    cp "$sample/answer" "$label-attempt/"
    cp "$prev/$syntax/starter" "$label-attempt/"
    if python3 -B pin.py "$label-attempt" "$syntax" transfer "$label" >"$label/log" 2>&1;then
      grep -qx pass "$sample/status"
      (cd "$label"; LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -EhasSorry -o Test.olean Test.lean)
      if test "$syntax" = slean;then
        check "$label-verified" slean "$sample/answer" "$(cat transfer/order)" "$(cat transfer/position)"
        cmp "$label/Candidate.lean" "$label-verified/Candidate.lean"
      fi
    else
      grep -qx fail "$sample/status"
    fi
    cmp "$sample/feedback" "$label/log"
  done
done
for sample in "$src/transfer/assist"/inspect-*;do
  test -d "$sample" || continue
  (
    mkdir "$(basename "$sample")"
    cd "$(basename "$sample")"
    cp ../{read.py,surface.py,spine.py,Replay.lean.in} .
    cp "$sample/answer" initial
    python3 -B read.py "$prev" slean initial "$(cat ../transfer/order)" "$(cat ../transfer/position)" >Replay.lean
    sed '/^private theorem accepted/,$d; /^import Candidate/d' Replay.lean >Diagnosis.lean
    echo '#eval IO.println (diagnosis.getD "matched")' >>Diagnosis.lean
    echo 'end Transfer' >>Diagnosis.lean
    lean -j1 -EhasSorry Diagnosis.lean >response 2>&1
    grep -qx pass "$sample/status"
    cmp response "$sample/feedback"
  )
done
RUN
