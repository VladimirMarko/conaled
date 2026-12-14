# From the repository root in the development shell.
set -eu
lake build Examples.ExpressionLibrary
d=experiments/expressions/front
h=experiments/expressions/histories
old=experiments/expressions/observation-trial
out=$(mktemp -d)
echo "Evidence in $out"
cat "$h/author/trial.forms" "$h/extension.forms" >"$out/base.forms"
python3 scripts/forms.py emit "$out/base.forms" >"$out/base.lean"
for stage in blue red; do
  for arm in lean forms; do
    root="$out/$arm-$stage"
    mkdir "$root"
    cp "$h/alternatives/Branches.lean" "$h/Bridge.lean" "$h/Correspondence.lean" \
      "$old/Contract.lean" "$d/Independent.lean" "$root/"
    if [[ $arm = forms ]]; then
      {
        cat "$out/base.forms"
        sed "s/^(def accent () Letter blue)$/(def accent () Letter $stage)/" "$d/peek.forms"
        sed -n '/^(prove respect/,$p' "$old/forms/change.forms"
      } >"$root/Expanded.forms"
      python3 scripts/forms.py emit "$root/Expanded.forms" >"$root/Expanded.lean"
      time python3 scripts/forms.py replay "$root/Expanded.forms" "$root/Expanded.lean" \
        --explicit >"$root/replay.log" || { tail -20 "$root/replay.log"; exit 1; }
    else
      {
        cat "$out/base.lean"
        sed "s/^def user_accent : Letter := blue$/def user_accent : Letter := $stage/" \
          "$d/native.lean.txt"
        sed -n '/^theorem user_respect/,$p' "$old/lean/change.lean.txt"
      } >"$root/Expanded.lean"
    fi
    echo "example : AuthorText.user_accent = SquareKit.Author.$stage := rfl" >>"$root/Independent.lean"
    echo "$arm $stage"
    lake env bash -eu -c '
      cd "$1"
      export LEAN_PATH="$PWD:$LEAN_PATH"
      for m in Expanded Branches Bridge Correspondence Contract Independent; do
        time lean -EhasSorry -j1 -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
          { tail -16 "$m.log";exit 1; }
      done
    ' _ "$root"
  done
done
