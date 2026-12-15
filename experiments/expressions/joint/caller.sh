#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
d=$(realpath "$(dirname "$0")")
t=$(mktemp -d)
echo "Caller in $t"
s=experiments/expressions/scope
lake build Examples.ExpressionLibrary Examples.ProjectWords >"$t/lake.log" 2>&1
for mode in original swap both;do
  work="$t/$mode"
  mkdir "$work"
  cp "$s/"{Args,words,Pair}.forms "$s/Pair.expected" "$work/"
  if [[ $mode != original ]];then patch --batch "$work/words.forms" "$d/swapped.diff";fi
  if [[ $mode == both ]];then patch --batch "$work/Pair.forms" "$d/compensated.diff";fi
  python3 scripts/forms-project.py emit "$work/Pair.forms" "$work/code"
  cp scripts/InspectEntry.lean "$work/"
  cp "$d/Caller.lean" "$work/code/"
  if [[ $mode == swap ]];then
    sed -i 's/((x ++ y) ++ x) ++ (x ++ y)/((y ++ x) ++ y) ++ (y ++ x)/' "$work/code/Caller.lean"
  fi
  lake env bash -eu -s "$work" <<'RUN'
cd "$1/code"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in $(cat order) Caller;do
  lean -EhasSorry -j1 -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
     { tail -12 "$m.log";exit 1; }
done
lean -j1 --run ../InspectEntry.lean ../Pair.expected AuthorFile_Pair Projects.P_Pair.entry_words
RUN
  python3 scripts/forms-project.py run "$work/Pair.forms" words 0 1 |tee "$work/response"
done
cmp "$t/original/response" "$t/both/response"
if cmp -s "$t/original/response" "$t/swap/response";then exit 1;fi
