#!/usr/bin/env bash
# From the repository root, pass the evidence directory from named/replay.sh.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
named=$(realpath "$1")
out=$(mktemp -d)
echo "Selection evidence in $out"
if [[ $# == 1 ]]; then set -- "$1" trial0 trial8 trial64 chain124 chain125; fi
for item in "${@:2}"; do
  dir=$out/$item
  case "$item" in
    chain*) bash "$d/chain.sh" "$named" "${item#chain}" "$dir"; project=$dir ;;
    trial0|trial8|trial64)
      mkdir "$dir"
      cp "$named/$item.forms" "$dir/input.forms"
      project=$named/$item ;;
    *) exit 1 ;;
  esac
  echo "$item"
  cp "$d/"*.lean "$dir/"
  cp "$d/../materialize/Capture.lean" "$dir/"
  cp "$d/../materialize/Base.lean" "$dir/"
  cp "$dir/input.forms" "$dir/evidence.forms"
  (cd "$dir";python3 "$d/chunk.py")
  lake env bash -eu -s "$dir" "$project" "$named/base/support" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$3:$LEAN_PATH"
build() {
  echo "$1"
  time lean -j1 -EhasSorry -Dprofiler=true -Dprofiler.threshold=0 -o "$1.olean" "./$1.lean" >"$1.profile" 2>&1 ||
    { grep -m3 -A5 'error' "$1.profile" || tail -8 "$1.profile";exit 1; }
  grep -E '^[[:space:]](elaboration|type checking|compilation \(IR\)|import) |^association |^closure |^quote |^checked |depends on axioms' "$1.profile" || true
}
for m in Capture Base Realization Live Spelling Fence Approved Inspect; do
  build "$m"
done
lean -j1 -EhasSorry --run Derive.lean
for m in Derived Bindings Checked Client Associate; do build "$m"; done
wc -c Derived.lean {Live,Base,Approved,Derived,Bindings,Checked,Client,Associate}.olean
RUN
  if [[ $item == trial0 ]]; then lake env bash "$d/controls.sh" "$named" "$dir"; fi
done
