#!/usr/bin/env bash
# From the project root. Keep the named and ordered consumers isolated.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
law=$d/../law
family=$d/../family
named=$d/../named
out=$(mktemp -d)
echo "Evidence in $out"
bash "$family/check.sh" "$family/trial.forms" "$out/base" >"$out/base.log" 2>&1 ||
  { tail -12 "$out/base.log"; exit 1; }
lake build Examples.WordRefresh Applications.Stack.Assembly >"$out/build.log" 2>&1 ||
  { tail -12 "$out/build.log"; exit 1; }
cp "$law"/{Separation,Repeated}.lean "$named"/{UseTable,Picker}.lean \
  "$d"/{OrderedRows,Pick,Bound,Cache,Scope}.lean "$out/base/support"
(cd "$out"; python3 "$d/generate.py" "$law/author.forms" 4 64)
for f in "$out"/*.forms; do
  dir=${f%.forms}
  mkdir "$dir"
  python3 scripts/forms.py emit "$f" >"$dir/Project.lean"
  cp "$d"/{Link,Query}.lean "$family/Installation.lean" "$law"/{LawClient,Iteration}.lean "$dir"
  sed 's/^  program := rfl/  program := SelectedRows.user_example.matchesSource/' \
    "$law/Recovered.lean" >"$dir/Recovered.lean"
done

lake env bash -eu -s "$out" "$d" <<'RUN'
out=$1
d=$2
sup=$out/base/support
cd "$sup"
export LEAN_PATH="$sup:$LEAN_PATH"
compile() {
  for m in "$@"; do
    lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { tail -15 "$m.log"; exit 1; }
  done
}
reject() {
  local pattern=$1 file=$2
  shift 2
  if "$@" >"$file" 2>&1; then echo "unexpected acceptance $file"; exit 1; fi
  grep -F "$pattern" "$file" || { tail -10 "$file"; exit 1; }
}
compile Repeated Separation UseTable Picker OrderedRows Bound Cache Scope
pick() { lean -j1 -EhasSorry --run "$sup/Pick.lean" "$input" "$1"; }
for sample in open4 swap4 open64 swap64 nested inline named aliases; do (
  echo "$sample"
  cd "$out/$sample"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  input=$out/$sample.forms
  compile Project Installation Link
  pick write >write
  compile Selected
  pick check >check
  head -2 check
  diff <(tail -n +3 write) <(tail -n +3 check)
  wc -c "$input" Project.lean Selected.lean Selected.olean
  compile Recovered LawClient Iteration Query
  cat Query.log
  case "$sample" in
    open*|swap*)
      n=${sample:4}
      reverse=false
      if [[ $sample == swap* ]]; then reverse=true; fi
      cp "$d/Probe.lean" .
      echo "#eval Ordered.trial $n $reverse" >>Probe.lean
      compile Probe
      cat Probe.log
      if [[ $n == 4 ]]; then
        mkdir manual
        lean -j1 -EhasSorry --run "$sup/Check.lean" "$input" "$PWD/manual" --law >ordinary
        sed 's/^def chosen /def ordinaryChosen /' manual/Selected.lean >Ordinary.lean
        cp "$d/Small.lean" .
        compile Ordinary Small
        grep '^manual ' Small.log
      fi ;;
    nested)
      cp "$d/Nested.lean" .
      compile Nested
      grep -Fx 63 Nested.log ;;
    inline|named)
      cp "$d/Factored.lean" .
      compile Factored
      grep -Fx 638 Factored.log
      if [[ $sample == inline ]]; then gates=381; else gates=21; fi
      grep -F "($gates," Query.log ;;
  esac
); done
input=$out/aliases.forms
for name in redirect collide; do (
  mkdir "$out/$name"
  cd "$out/$name"
  export LEAN_PATH="$PWD:$out/aliases:$LEAN_PATH"
  if [[ $name == redirect ]]; then
    sed '/user_example.*:=/s/SelectedRows.user_twin/SelectedRows.user_alias/g' ../aliases/Selected.lean >Selected.lean
    pattern='user_example/right expected SelectedRows.user_twin'
  else
    sed '/^def SelectedRows.user_twin /s/cacheRow 0 _ 2/cacheRow 0 _ 1/' ../aliases/Selected.lean >Selected.lean
    pattern='user_twin key'
  fi
  compile Selected
  reject "$pattern" reject.log pick check
); done
cd "$out/aliases"
export LEAN_PATH="$PWD:$LEAN_PATH"
sed 's/derive user_active user_activeLaw/derive user_active (user_law user_steps)/' Recovered.lean >OtherProof.lean
reject 'unexpected law application' proof.log lean -j1 -EhasSorry OtherProof.lean
RUN
