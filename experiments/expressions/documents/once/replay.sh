# From the repository root in the development shell.
set -eu
d=experiments/expressions/documents/once
out=$(mktemp -d)
echo "Evidence in $out"
lake build Examples.ExpressionLibrary Applications.Stack.Comparison
python3 "$d/test-intro.py"
python3 "$d/prepare.py" "$out"
cmp "$d/../author/edit.forms" "$out/doc/old/input.forms"
cmp "$d/../style/style.forms" "$out/style/old/input.forms"
cp "$d/../rows/"*.lean "$out/doc/"
cp "$d/../style/"*.lean "$out/style/"
for folder in "$out"/{doc,style}/*/; do
  if [[ $folder == "$out"/doc/* ]]; then
    file=Authored
    cp "$d/../author/"{Recover,Equivalent}.lean "$d/doc/Intent.lean" "$folder"
    case "$folder" in
      */plan/|*/choice/) cp "$d/doc/"{Check,Fallback}.lean "$folder";;
      */shared/) cp "$d/doc/Check.lean" "$folder";;
    esac
  else
    file=Styled
    cp "$d/../style/LinkStyle.lean" "$d/style/Intent.lean" "$folder"
  fi
  python3 scripts/forms.py emit "$folder/input.forms" >"$folder/$file.lean"
done
lake env bash "$d/check.sh" "$out"
bash "$d/controls.sh" "$out"
