#!/usr/bin/env bash
set -euo pipefail
test "$#" = 2 || { echo "usage: bash $0 Agda-v2.8.0.2-linux.tar.xz v2.3.tar.gz" >&2; exit 2; }
here=$(dirname "$0")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$1" "$work/compiler.tar.xz"
cp "$2" "$work/library.tgz"
mkdir -p "$work/src/scripts" "$work/home/config"
cp "$here"/*.{agda,lean,py} "$here/../clients/AgdaClient.agda" "$work/src/"
cp scripts/project_sources.py "$work/src/scripts/"
sed '1s/^import SquareApplications$/import Tables/' ProofAudit.lean >"$work/src/ProofAudit.lean"
(
  cd "$work"
  sha256sum -c <<'HASH'
2bcf24bb561b1be859bba841e5d67962d1616b3251bc147f878e4f60a2fbd9f7  compiler.tar.xz
407286af16f2b5b8aebe577b3610ae9b40ce296ed3c03c66444b5801c2fa3012  library.tgz
HASH
  tar -xf compiler.tar.xz
  tar -xf library.tgz
  export PATH="$PWD:$PATH" HOME="$PWD/home" XDG_DATA_HOME="$PWD/home" AGDA_DIR="$PWD/home/config"
  agda --setup
  cd src
  python3 compare.py
)
lake build Applications.FRP.FiniteSumReactive
lake env bash -eu -s "$work/src" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in Bridge Edited Tables ProofAudit; do
  lean -j2 -EhasSorry -o "$mod.olean" "$mod.lean" >"$mod.log" 2>&1 || {
    tail -30 "$mod.log"; exit 1;
  }
done
grep 'project modules' ProofAudit.log
grep 'Proof audit PASSED' ProofAudit.log
cat >Stale.lean <<'EOF2'
import Tables
open Surfaces
theorem stale : edited = originalGraph := by
  funext s x
  cases x with
  | inl b | inr b => cases s <;> cases b <;> rfl
EOF2
if lean Stale.lean >stale.log 2>&1; then exit 1; fi
grep -m1 'rfl.*failed' stale.log || { head stale.log; exit 1; }
RUN
