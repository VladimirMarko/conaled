#!/usr/bin/env bash
# Run from the project root. Keep generated projects in separate directories.
set -euo pipefail
d=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
law=$d/../law
family=$d/../family
bash "$family/check.sh" "$family/trial.forms" "$out/base" >"$out/base.log" 2>&1 ||
  { tail -12 "$out/base.log"; exit 1; }
lake build Applications.Stack.Assembly >"$out/build.log" 2>&1 ||
  { tail -12 "$out/build.log"; exit 1; }
cp "$law"/{Separation,Repeated}.lean "$d"/{UseTable,Boundary,Picker,Pick}.lean "$out/base/support"
(cd "$out"; python3 "$d/make.py" "$law/author.forms" 0 8 64)
for f in "$out"/*.forms; do
  dir=${f%.forms}
  mkdir "$dir"
  echo "emit ${dir##*/}"
  time python3 scripts/forms.py emit "$f" >"$dir/Project.lean"
  cp "$d"/{Link,Observe,Small}.lean "$family/Installation.lean" "$law"/{LawClient,Iteration}.lean "$dir"
  sed 's/^  program := rfl/  program := SelectedRows.user_example.matchesSource/' \
    "$law/Recovered.lean" >"$dir/Recovered.lean"
done

lake env bash -eu -s "$out" <<'RUN'
out=$1
sup=$out/base/support
cd "$sup"
export LEAN_PATH="$sup:$LEAN_PATH"
compile() {
  echo "check $1"
  time lean -j1 -EhasSorry -o "$1.olean" "$1.lean" >"$1.log" 2>&1 ||
    { tail -12 "$1.log"; exit 1; }
}
reject() {
  local pattern=$1 file=$2
  shift 2
  if "$@" >"$file" 2>&1; then echo "unexpected acceptance $file"; exit 1; fi
  grep -F "$pattern" "$file" || { tail -10 "$file"; exit 1; }
}
for m in Repeated Separation UseTable Picker; do compile "$m"; done
lean -j1 -EhasSorry --run Boundary.lean "$out/trial8.forms"
for sample in trial0 trial8 trial64 other trial0Edit otherEdit; do (
  echo "$sample"
  cd "$out/$sample"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  input=$out/$sample.forms
  compile Project
  if [[ $sample != trial64 ]]; then
    echo ordinary
    time lean -j1 -EhasSorry --run "$sup/Check.lean" "$input" "$PWD" --law >ordinary
    sed 's/^def chosen /def ordinaryChosen /' Selected.lean >Ordinary.lean
    wc -c Selected.lean
    compile Ordinary
  fi
  compile Installation
  compile Link
  pick() { lean -j1 -EhasSorry --run "$sup/Pick.lean" "$input" "$1"; }
  time pick write >write
  wc -c "$input" Project.lean Selected.lean
  compile Selected
  time pick check >check
  head -2 write
  head -2 check
  diff <(tail -n +3 write) <(tail -n +3 check)
  for m in Recovered LawClient Iteration Observe; do compile "$m"; done
  case "$sample" in
    trial64) expected=1180591620717411303444; grep -Fx 'rows 73 uses 139' check ;;
    trial8) expected=16404 ;;
    trial0Edit) expected=148 ;;
    *) expected=84 ;;
  esac
  grep -Fx "$expected" Observe.log
  if [[ $sample != trial64 ]]; then
    compile Small
    grep '^lower ' Small.log
  fi
); done

mkdir "$out/wrong"
cd "$out/wrong"
export LEAN_PATH="$PWD:$out/trial0:$LEAN_PATH"
sed '/^def SelectedRows.user_row0 /s/SelectedRows.user_twin/SelectedRows.user_alias/' \
  ../trial0/Selected.lean >Selected.lean
cp ../trial0/{Recovered,LawClient,Iteration,Observe}.lean .
for m in Selected Recovered LawClient Iteration Observe; do compile "$m"; done
grep -Fx 84 Observe.log
reject 'AuthorText.user_row0/right expected SelectedRows.user_twin' edge.log \
  lean -j1 -EhasSorry --run "$sup/Pick.lean" "$out/trial0.forms" check
sed 's/derive user_active user_activeLaw/derive user_active (user_law user_steps)/' \
  Recovered.lean >OtherProof.lean
reject 'unexpected law application' proof.log lean -j1 -EhasSorry OtherProof.lean

# Recheck in fresh processes without replacing any audited modules.
for trial in trial0 trial8 trial64; do (
  cd "$out/$trial"
  export LEAN_PATH="$PWD:$sup:$LEAN_PATH"
  modules=(Project Selected)
  if [[ $trial == trial8 ]]; then modules+=(Ordinary); fi
  for m in "${modules[@]}"; do
    log="$out/$trial-$m.profile"
    echo "profile $trial $m"
    lean -j1 -EhasSorry -Dprofiler=true -Dprofiler.threshold=0 \
      -o "$out/$trial-$m.olean" "$m.lean" >"$log" 2>&1 ||
      { tail -12 "$log"; exit 1; }
    grep -E '^[[:space:]](elaboration|type checking|compilation \(IR\)|import) ' "$log"
  done
); done
RUN
