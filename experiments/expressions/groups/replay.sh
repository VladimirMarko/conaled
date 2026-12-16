#!/usr/bin/env bash
# Arguments are the evidence directories from the guarded and draw replays.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
guard=$(realpath "$1")
draw=$(realpath "$2")
test -s "$guard/Feedback.olean"
test -s "$draw/base/Interface.olean"
out=$(mktemp -d)
echo "Evidence in $out"
PYTHONPATH=scripts python3 -B "$d/selection.py"
PYTHONPATH=scripts python3 -B "$d/compare.py" "$out"
lake env bash -eu -s "$d" "$out" "$guard" "$draw" <<'RUN'
d=$1
out=$2
export LEAN_PATH="$out/support:$3:$4/base:$LEAN_PATH"
build() (
  cd "$1"
  shift
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for n in "$@";do
    lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
      { tail -12 "$n.log";exit 1; }
  done
)
mkdir "$out/support"
cp "$d"/{Forward,Totals,Edges}.lean "$out/support/"
build "$out/support" Forward Totals Edges
for route in selected forward private;do
  work="$out/$route"
  cp experiments/expressions/codata/{Twin,Growth}.forms "$work/"
  cp experiments/expressions/guarded/Compare.lean "$d/Probe.lean" "$work/"
  for name in Cross Rapid TapeExample;do
    test -f "$work/$name.forms" || continue
    python3 -B scripts/forms-project.py emit "$work/$name.forms" "$work/$name"
    cp "$work/$name"/AuthorFile_*.lean "$work/"
  done
  build "$work" AuthorFile_Twin AuthorFile_Growth AuthorFile_Cross AuthorFile_Rapid Compare Probe
  LEAN_PATH="$work:$LEAN_PATH" lean -j1 --run "$d/Edges.lean" Compare \
    Projects.P_{Cross,Rapid}.user_{sumLaw,totals,sums} >"$work/edges"
  case "$route" in
    selected) law=Feedback.accumulated ;;
    forward) law=Forward.accumulated ;;
    private) law=Totals.law ;;
  esac
  for n in Cross Rapid;do
    grep -Fx "body Projects.P_$n.user_sumLaw $law" "$work/edges"
  done
done
build "$out/selected" AuthorFile_TapeExample
LEAN_PATH="$out/selected:$LEAN_PATH" lean -j1 --run "$d/Edges.lean" \
  AuthorFile_TapeExample SingleDraw.start >"$out/tape"
grep -Fx 'owner SingleDraw.start Steps' "$out/tape"
bash "$d/export.sh" "$out"
bash "$d/controls.sh" "$out"
bash "$d/challenge.sh" "$out"
# Reconstruct every emitted bundle, then check its library claims per provider.
PYTHONPATH=scripts python3 -B - "$out" <<'PY'
from pathlib import Path
import runpy
import sys

project = runpy.run_path("scripts/forms-project.py")
claims = {}
orders = sorted(Path(sys.argv[1]).glob("*/*/order"))
if len(orders) != 13:
    raise ValueError("unexpected number of emitted bundles")
for order in orders:
    directory = order.parent
    name = "TapeExample" if directory.name == "swapped" else directory.name
    units, _, providers = project["build"](directory.parent / (name + ".forms"))
    for file, data in project["bundle"](units).items():
        if (directory / file).read_bytes() != data:
            raise ValueError(f"stale translation in {directory / file}")
    for provider, entries in providers.items():
        claims.setdefault(provider, []).extend(entries)
project["check_providers"](claims)
print("isolated library checks", len(claims), "providers across", len(orders), "bundles")
PY
RUN
