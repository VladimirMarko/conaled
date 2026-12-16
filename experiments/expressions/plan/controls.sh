#!/usr/bin/env bash
# Run inside the Lean environment with the supervisor's LEAN_PATH.
set -euo pipefail
out=$1
saved=$2
d=$(realpath "$(dirname "$0")")
for mode in alias index proof helper body extra; do (
  dir=$saved/$mode
  mkdir "$dir"
  cd "$dir"
  cp "$out/trial0/"{Project,Installation,Link,Selected,Recovered,LawClient,Iteration,Observe}.lean .
  cp "$saved/"{Derived,Realization,Spelling}.lean .
  cp "$out/trial0.forms" input.forms
  export LEAN_PATH="$dir:$saved:$out/base/support:$LEAN_PATH"
  case "$mode" in
    alias) sed -i '/^def SelectedRows.user_row0 /s/SelectedRows.user_twin/SelectedRows.user_alias/' Selected.lean ;;
    index) sed -i '/^def SelectedRows.user_row0 /s/cat 0 _ _ /cat 0 _ AuthorText.user_alias /' Selected.lean ;;
    proof) sed -i '/^theorem user_activeLaw /{n;s/^  (/  id (/;}' Project.lean ;;
    helper) sed -i 's/fun u => u i/fun u => id (u i)/' Link.lean ;;
    body) sed -i '/^def user_twin /{n;s/user_xref/user_alias/;}' Project.lean ;;
    extra) echo 'def unrelated := false' >> Project.lean ;;
  esac
  for m in Project Installation Link Selected Recovered LawClient Iteration Observe Realization Derived Spelling; do
    lean -j1 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { tail -12 "$m.log"; exit 1; }
  done
  grep -Fx 84 Observe.log
  cat >Challenge.lean <<'LEAN'
import Inspect
import Derived
import Spelling
open Lean NamedRows
run_cmd do
  let env ← getEnv
  let some es := AuthorSource.readFile (← IO.FS.readBinFile "input.forms") | throwError "source"
  let rs ← ofExcept (NamedRows.select es)
  ofExcept (verify env rs)
  IO.println "passed old check"
  for (n,e) in requests rs do
    unless agrees env.find? (n,e) do throwError "application or index mismatch at {n}"
  IO.println "passed application check"
LEAN
  echo 'run_cmd Fence.inspect' >>Challenge.lean
  if lean -j1 -EhasSorry Challenge.lean >message 2>&1; then
    test "$mode" = extra
  else
    case "$mode" in
      alias) grep -F 'user_row0/right expected SelectedRows.user_twin' message ;;
      index) grep -Fx 'passed old check' message;grep -F 'index mismatch at SelectedRows.user_row0' message ;;
      proof) grep -F 'record changed AuthorText.user_activeLaw' message ;;
      body) grep -F 'record changed AuthorText.user_twin' message ;;
      helper) grep -F 'record changed NamedTrial.input' message ;;
      *) cat message; exit 1 ;;
    esac
  fi
  echo "$mode ok"
); done
