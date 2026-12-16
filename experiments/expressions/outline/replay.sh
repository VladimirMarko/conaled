#!/usr/bin/env bash
# Give the output directory of the chains replay.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$(realpath "$1")
out=$(mktemp -d)
echo "Evidence in $out"
for name in chain.py Chains.lean;do cmp "$base/$name" "$d/../chains/$name";done
cmp "$base/forms.py" scripts/forms.py
cp "$base"/{*.olean,chain.py,lookup.py,goals.py,forms.py,assist.py,Suggest.lean,Inspect.lean} "$out/"
cp "$d"/{*.forms,test_pool.py} "$out/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  python3 -B test_pool.py
  python3 -B assist.py Complete.forms expanded >offer.log
  grep -Fx "((point p) x)" expanded/arguments.log
  python3 -B forms.py check expanded/expanded.forms
  python3 -B forms.py check Delivered.forms
' _ "$out"
