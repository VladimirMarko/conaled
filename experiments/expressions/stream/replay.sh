#!/usr/bin/env bash
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
bash "$d/manual.sh" "$out/base"
lake build Examples.ExpressionLibrary >"$out/build.log" 2>&1 ||
  { tail -20 "$out/build.log"; exit 1; }
lake env bash -eu -s "$out" "$d" <<'RUN'
out=$1
d=$2
export LEAN_PATH="$out/base:$LEAN_PATH"
cp "$d/Adapter.lean" "$out/base"
(cd "$out/base" && lean -j1 -EhasSorry -o Adapter.olean Adapter.lean)
cli() {
  local mode=$1
  shift
  python3 scripts/forms-project.py "$mode" "$d/Stream.forms" "$@"
}
cli emit "$out/project"
cli replay "$out/project" >"$out/checked"
cli inspect "$d/Stream.expected"
cli run stream 2 0 0 >"$out/chunks"
lean -j1 -EhasSorry --run "$out/base/Direct.lean" 2 0 0 >"$out/ordinary"
diff -u "$out/ordinary" "$out/chunks"
cat "$out/chunks"
build() (
  cd "$1"
  shift
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for f in $(cat order) "$@"; do
    lean -j1 -EhasSorry -o "$f.olean" "$f.lean" >"$f.log" 2>&1 ||
      { tail -18 "$f.log"; exit 1; }
  done
)
cp "$d"/{Installed,Select,Replace}.lean "$out/project"
build "$out/project" Installed Select Replace
for m in move local wrong; do
  dir="$out/$m"
  mkdir "$dir"
  cp "$d"/{Stream,Pattern,Policy}.forms "$dir"
  case "$m" in
    move)
      echo '(def redirect ((s Letter) (b Letter)) Letter (move s b))' >>"$dir/Policy.forms"
      sed -i 's/from Policy move move/from Policy redirect move/' "$dir/Stream.forms"
      ;;
    local)
      sed -i '/^(def term/i (def shadow ((n Depth)) (Tree token n) (choose n))' "$dir/Pattern.forms"
      sed -i 's/share (choose n)/share (shadow n)/' "$dir/Pattern.forms"
      ;;
    wrong)
      sed -i 's/Letter state blue red/Letter blue red state/' "$dir/Policy.forms"
      ;;
  esac
  python3 scripts/forms-project.py emit "$dir/Stream.forms" "$dir/src"
  cp "$d"/{Installed,Select}.lean "$dir/src"
  if [[ "$m" = wrong ]]; then
    build "$dir/src" Select
    reject=Installed
    message='user_move false'
  else
    build "$dir/src" Installed
    reject=Select
    message='selection mismatch'
  fi
  if (cd "$dir/src" && LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -EhasSorry "$reject.lean") \
      >"$dir/error" 2>&1; then exit 1; fi
  grep -F "$message" "$dir/error"
done
RUN
