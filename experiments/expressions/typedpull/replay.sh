#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build SquareKit.FirstOrderSubstitution Applications.Optimization.Joint >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
bash "$here/../emitted/replay.sh" >"$out/emitted.log" 2>&1 ||
  { tail -15 "$out/emitted.log"; exit 1; }
base=$(sed -n '1s/^Evidence in //p' "$out/emitted.log")
fusion=$(sed -n '1s/^Evidence in //p' "$base/fusion.log")
held=$(sed -n '1s/^Evidence in //p' "$fusion/held.log")
cp "$here"/*.lean "$out/"
lake env bash -eu -s "$out" "$base" "$fusion" "$held" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$3:$4:$LEAN_PATH"
for mod in Splice Cuts Loops Dispatch Lower Executable Reduction Affine Offer ControlsPull Measure Independent IndependentCheck JointPull; do
  lean -j1 -EhasSorry -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 ||
    { head -20 "$mod.log"; exit 1; }
done
RUN
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$here/../emitted"
python3 "$here/observe.py" <"$out/Measure.log"
python3 "$here/change.py" <"$out/IndependentCheck.log"
