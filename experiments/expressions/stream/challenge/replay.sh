#!/usr/bin/env bash
# Pass the printed output directory of the baseline replay.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Challenge evidence in $out"
base=$(realpath "$1")
test -f "$base/project/Select.olean"
(cd "$d/.." && sha256sum -c frozen.sha256)
cp "$d/ordinary/"*.lean "$d/setter/Reference.lean" "$d/"*.lean "$out/"
cp "$d/../"*.forms "$d/forms/"*.forms "$out/"
lake env bash -eu -s "$d" "$out" "$base" <<'RUN'
d=$1
out=$2
base=$3
export LEAN_PATH="$out:$base/base:$LEAN_PATH"
build() (
  cd "$out"
  for f in "$@";do
    lean -j1 -EhasSorry -o "$f.olean" "$f.lean" >"$f.log" 2>&1 ||
      { tail -20 "$f.log"; exit 1; }
  done
)
build Pulse PulseChecks Reference Invisible
for root in Pulse PulseReplace PulseCases; do
  python3 scripts/forms-project.py emit "$out/$root.forms" "$out/src-$root"
  python3 scripts/forms-project.py replay "$out/$root.forms" "$out/src-$root" >"$out/$root.check"
  for f in "$out/src-$root/"*.lean;do
    target="$out/$(basename "$f")"
    if test -f "$target";then cmp "$f" "$target";else cp "$f" "$target";fi
  done
done
cmp "$base/project/AuthorFile_Pattern.lean" "$out/AuthorFile_Pattern.lean"
python3 scripts/forms-project.py inspect "$out/Pulse.forms" "$d/forms/Pulse.expected"
python3 scripts/forms-project.py run "$out/Pulse.forms" pulse 4 00 00 >"$out/via-cli"
export LEAN_PATH="$out:$base/project:$base/base:$LEAN_PATH"
build AuthorFile_PulsePolicy AuthorFile_Pulse AuthorFile_PulseCases AuthorFile_PulseReplace \
  Agreement InspectPulse
echo 'import AuthorFile_Pulse
def main := AuthorProject.run Projects.P_Pulse.entry_pulse' >"$out/ProjectRun.lean"
build ProjectRun
for args in '3 0 00' '4 00 00' '2 0 1' '1 0 0' '0 - -' '1 1 -'; do
  read -r -a words <<<"$args"
  lean -j1 -EhasSorry --run "$out/Pulse.lean" "${words[@]}" >>"$out/direct"
  lean -j1 -EhasSorry --run "$out/ProjectRun.lean" "${words[@]}" >>"$out/project"
done
diff -u "$out/direct" "$out/project"
cat "$out/project"
sed -n '3,4p' "$out/project" | diff -u - "$out/via-cli"
grep -Fx 'resume right factors [1, 1, 1] last 1' "$out/via-cli"
RUN
