#!/usr/bin/env bash
# Run from the repository root.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.LevelChoices Examples.ExpressionLibrary SquareKit.Internal.GraphArtifactEquality \
  >"$out/build.log" 2>&1 || { tail -15 "$out/build.log"; exit 1; }
mkdir "$out/support"
cp "$d/../correspondence"/{Source,Reader}.lean "$d"/*.lean "$out/support"
cp "$d"/*.forms "$out/"
python3 "$d/variants.py" "$d" "$out"
wc -c "$out"/*.forms
for trial in direct implicit adapters bit lift; do
  mkdir "$out/$trial"
  case $trial in
    direct|lift) PYTHONPATH="$PWD/scripts" python3 "$d/emit.py" "$out/$trial.forms" ;;
    *) python3 scripts/forms.py emit "$out/$trial.forms" | sed '1cimport Library' ;;
  esac >"$out/$trial/Project.lean"
done
mkdir "$out/wrongLevel" "$out/wrongRef"
sed '/user_A user_x)/s/viaLift».{0,1}/viaLift».{0,0}/' "$out/lift/Project.lean" >"$out/wrongLevel/Project.lean"
sed 's/eliminateNone».{0}/noneSmall»/' "$out/direct/Project.lean" >"$out/wrongRef/Project.lean"
sed 's/liftAtSS liftAtSL/viaLift/;s/liftAtS[SL]/viaLift/g' "$out/lift.forms" >"$out/noHint.forms"
sed '/pickAtSL A B/s/pickAtSL A B x (pickAtLS/pickAtLS A B x (pickAtSL/' "$out/direct.forms" >"$out/swapped.forms"

lake env bash -eu -s "$out" <<'RUN'
out=$1
cd "$out/support"
export LEAN_PATH="$PWD:$LEAN_PATH"
compile() {
  lean -j1 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { tail -15 "$1.log"; exit 1; }
}
for m in Source Reader Check Library; do compile "$m"; done
lean -j1 -EhasSorry --run Specialize.lean
for trial in direct implicit adapters bit lift wrongLevel wrongRef; do
  (cd "$out/$trial"; compile Project)
done
inspect() {
  lean -j1 -EhasSorry --run Read.lean "$out/$1.forms" "$out/$2" "$3"
}
fail() {
  if inspect "$1" "$2" "$3" >"$out/$2-$3.log" 2>&1; then
    echo "unexpected pass $2"; exit 1
  fi
  grep -F "$4" "$out/$2-$3.log" || { tail -3 "$out/$2-$3.log"; exit 1; }
}
inspect direct direct explicit >"$out/choices"
inspect implicit implicit reconstruct >"$out/inferred"
cat "$out/choices" "$out/inferred"
diff <(sed '$d' "$out/choices") <(sed '$d' "$out/inferred")
test "$(grep -c 'SquareKit.Author.pairAt' "$out/choices")" = 6
inspect adapters adapters prior
inspect bit bit prior
inspect lift lift explicit
fail lift wrongLevel explicit 'saw second/value/body/body/f/f SquareKit.Author.viaLift [0, 0]'
fail direct wrongRef explicit 'SquareKit.Author.noneSmall'
fail swapped direct explicit 'SquareKit.Author.pickAt [1, 0]'
fail noHint lift reconstruct 'unsupported reconstruction'
RUN
