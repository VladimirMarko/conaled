#!/usr/bin/env bash
# Supply the directories printed by the draw baseline and challenge replays.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
base=$(realpath "$1")
challenge=$(realpath "$2")
out=$(mktemp -d)
echo "Extension evidence in $out"
# Reconstruct the pre-task spelling of the proof field for the freeze check.
mkdir "$out/frozen"
for f in Combined Kit; do
  sed 's/local_law/localLaw/g' "$d/$f.lean" >"$out/frozen/$f.lean"
done
(cd "$out/frozen"; sha256sum -c "$d/frozen.sha256")
cp "$d/"*.lean "$d/"*.forms "$d/../draw/TapeExample.forms" "$out/"
lake env bash -eu -s "$out" "$base" "$challenge" <<'RUN'
cd "$1"
export LEAN_PATH="$1:$2/base:$3:$2/translation:$LEAN_PATH"
for f in Combined Kit Expose Impression Compare Weave Select Refute;do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean"
done
RUN
export LEAN_PATH="$out:$base/base${LEAN_PATH:+:$LEAN_PATH}"
for app in Second DirectSecond ProjectedSecond;do
  python3 scripts/forms-project.py emit "$out/$app.forms" "$out/$app"
  python3 scripts/forms-project.py replay "$out/$app.forms" "$out/$app" > "$out/$app.log"
  cmp "$base/translation/AuthorFile_TapeExample.lean" "$out/$app/AuthorFile_TapeExample.lean"
  cp "$out/$app/"*.lean "$out/"
done
lake env bash -eu -s "$out" "$base" "$challenge" <<'RUN'
cd "$1"
export LEAN_PATH="$1:$2/base:$3:$2/translation:$LEAN_PATH"
for f in AuthorFile_Layer AuthorFile_Second AuthorFile_DirectLayer AuthorFile_DirectSecond AuthorFile_Projection AuthorFile_ProjectedLayer AuthorFile_ProjectedSecond Installed Routes;do
  lean -j1 -EhasSorry -o "$f.olean" "$f.lean" >"$f.log" || { tail -30 "$f.log";exit 1; }
done
echo 'Three routes checked'
RUN
