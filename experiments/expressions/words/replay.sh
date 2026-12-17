#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
old=$here/../roles
logs=$(mktemp -d)
bash "$old/replay.sh" >"$logs/base" 2>&1 || { tail "$logs/base"; exit 1; }
out=$(sed -n '1s/^Evidence in //p' "$logs/base")
echo "Evidence in $out"
lake build Applications.Stack.Machine >"$logs/build" 2>&1 || { tail "$logs/build"; exit 1; }
# Use the very modules just emitted and tested by the ordinary checker.
cp "$here"/{Order,Source,Wiring}.lean "$out"
lake env bash -eu -s "$out" "$here" "$old" <<'RUN'
out=$1 here=$2 old=$3
export LEAN_PATH="$out:$LEAN_PATH"
build() (
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -j1 -EhasSorry -o "$2.olean" "$2.lean"
)
reject() {
  if build "$1" "$2" >"$1/$2.rejected" 2>&1; then
    echo "unexpected success $1/$2" >&2; exit 1
  fi
  grep -F "$3" "$1/$2.rejected"
}
inspect() {
  python3 -B "$here/explain.py" "$1" "$2/Installed.lean"
  build "$2" Installed >"$2/show" || { cat "$2/show"; exit 1; }
  cat "$2/show"
  grep -Fx "\"$3\"" "$2/show"
}
build "$out" Order
build "$out" Wiring
build "$out" Source
for item in types:abc laws:cab wrong:bca; do
  r=${item%:*}
  inspect "$old/$r/Client.forms" "$out/$r" "${item#*:}"
  cp "$here/Check.lean" "$out/$r"
  build "$out/$r" Check
done
grep -Fx '"(carry c (carry a b))"' "$out/laws/show"
grep -Fx '"(roll (roll b a) c)"' "$out/laws/show"
# With the same name, upper now uses carry. At the missing window both
# orders still overflow. Check the definition independently of the byte pin.
rebind=$out/rebind
mkdir "$rebind"
sed 's/(Segment roll) upper/(Segment carry) upper/' "$old/laws/Client.forms" >"$rebind/Client.forms"
emit() {
  python3 -B scripts/forms-project.py emit "$1/Client.forms" "$1/gen"
  python3 -B scripts/forms-project.py replay "$1/Client.forms" "$1/gen" >"$1/rechecked" ||
    { cat "$1/rechecked"; exit 1; }
  build "$1/gen" AuthorFile_Client >"$1/emitted" || { cat "$1/emitted"; exit 1; }
}
emit "$rebind"
cp "$out/laws/Installed.lean" "$rebind/gen/Stale.lean"
reject "$rebind/gen" Stale 'error:'
grep -F "  sourceHex" "$rebind/gen/Stale.rejected" >/dev/null
grep -F "user_link s x y z = submitted.summary s x y z" "$rebind/gen/Stale.rejected"
inspect "$rebind/Client.forms" "$rebind/gen" abc
cp "$old"/{Intent,Guess}.lean "$rebind/gen"
build "$rebind/gen" Intent
build "$rebind/gen" Guess

for trial in before after; do
  dir=$out/$trial
  mkdir "$dir"
  head -n 6 "$old/Client.forms" >"$dir/Client.forms"
  if [ "$trial" = before ]; then
    echo '  (upper s (lower s b a) (lower s (upper s a b) b)))' >>"$dir/Client.forms"
    expected=babba
  else
    echo '  (lower s (lower s b a) (lower s (upper s a b) b)))' >>"$dir/Client.forms"
    expected=babab
  fi
  emit "$dir"
  inspect "$dir/Client.forms" "$dir/gen" "$expected"
  cp "$here/Transfer.lean" "$dir/gen"
done
reject "$out/before/gen" Transfer 'unsolved goals'
build "$out/after/gen" Transfer
RUN
