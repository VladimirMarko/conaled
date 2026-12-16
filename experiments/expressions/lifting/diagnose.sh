#!/usr/bin/env bash
# Optional probe on the pinned Lean version. Use the Authors directory from replay.sh.
set -euo pipefail
d=$(realpath "$1/plain")
tmp=$(mktemp -d)
cp "$d/Regs.forms" "$tmp/Direct.forms"
cat >>"$tmp/Direct.forms" <<'FORMS'
(def calculate ((V Small) (t (Raw lang V)) (e (Env V))) N
  (byCases V (fold t) e))
FORMS
echo "Compiler probe in $tmp"
if LEAN_PATH="$d" python3 scripts/forms-project.py check "$tmp/Direct.forms" >"$tmp/log" 2>&1;then
  echo 'Compilation succeeded. Reassess whether this workaround is needed.'
else
  grep -F 'Failed to find LCNF signature for SquareKit.DependentTheoryMaps.Expr.recOn' "$tmp/log"
fi
