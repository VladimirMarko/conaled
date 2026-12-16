#!/usr/bin/env bash
set -eu
tool=$(realpath scripts/forms-project.py)
source_dir=$(realpath "$(dirname "$0")")
out=$(realpath "$1")
m=$out/mutations
export PYTHONPATH="$(realpath scripts)"
python3 -B "$source_dir/mutations.py" "$out"
cp experiments/expressions/codata/Twin.forms "$m/"
reject() {
  local tag=$1 reason=$2
  shift 2
  if "$@" >"$m/$tag.log" 2>&1;then echo "unexpected pass $tag";exit 1;fi
  grep -m1 -F "$reason" "$m/$tag.log" || { tail -10 "$m/$tag.log";exit 1; }
}
cp "$source_dir"/authors/SharedThin.forms "$out/selected/"{Twin,Growth,Cross,Rapid}.forms "$m/"
sed '/(library (Totals) (Totals law) law)/d' "$source_dir/authors/SharedProof.forms" >"$m/Narrow.forms"
reject narrow "unknown name law" python3 -B "$tool" emit "$m/Narrow.forms" "$m/narrow"
reject missing 'unknown name accumulated' python3 -B "$tool" emit "$m/Missing.forms" "$m/missing"
reject wrong 'Init _root_.«Feedback».«lift»' python3 -B "$tool" check "$m/Wrong.forms"
python3 -B "$tool" emit "$m/TapeExample.forms" "$m/swapped"
reject stale "stale translation" python3 -B "$tool" replay "$m/TapeExample.forms" "$out/selected/TapeExample"
cp "$m/swapped/AuthorFile_TapeExample.lean" "$m/"
cp "$out/forward/"{Cross,Rapid}.forms "$out/forward/Compare.lean" "$m/"
for n in Cross Rapid;do
  python3 -B "$tool" emit "$m/$n.forms" "$m/$n"
  cp "$m/$n/AuthorFile_$n.lean" "$m/"
done
cd "$m"
export LEAN_PATH="$m:$LEAN_PATH"
for n in AuthorFile_TapeExample Forward AuthorFile_Cross AuthorFile_Rapid;do
  lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
    { tail -12 "$n.log";exit 1; }
done
reject early 'type mismatch' lean -j1 -EhasSorry Compare.lean
cmp AuthorFile_Cross.lean "$out/forward/Cross/AuthorFile_Cross.lean"
cmp AuthorFile_Rapid.lean "$out/forward/Rapid/AuthorFile_Rapid.lean"
