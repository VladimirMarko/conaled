#!/usr/bin/env bash
# From the repository root in the project shell, with Beluga on PATH.
set -euo pipefail
src=experiments/contextual-packets
out=$(mktemp -d)
echo "Exchange files and diagnostics in $out"
lake env lean -EhasSorry --run "$src/Exchange.lean" "$out"

beluga "$out/Good.bel" >"$out/Good.log" 2>&1 || { cat "$out/Good.log"; exit 1; }
grep -Fq "tag (standard zero)" "$out/Good.bel"
echo "accepted both nested swaps"
for name in Capture Choice Short; do
  # Only the claimed result changes. Both substitution derivations are fixed.
  grep -v '^rec exchangeLast :' "$out/Good.bel" >"$out/base"
  grep -v '^rec exchangeLast :' "$out/$name.bel" >"$out/probe"
  cmp "$out/base" "$out/probe"
  if beluga "$out/$name.bel" >"$out/$name.log" 2>&1; then
    echo "unexpected acceptance of $name" >&2
    exit 1
  fi
  grep -Fq 'Expected type:' "$out/$name.log"
  grep -Fq 'Inferred type:' "$out/$name.log"
  grep -Fq 'lastPacket (succ v0)' "$out/$name.log"
  echo "rejected $name by conversion"
done
