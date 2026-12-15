#!/usr/bin/env bash
# Replay the failed submissions against each stage's checked dependencies.
set -euo pipefail
stage=$1
out=$(realpath "$2")
case "$stage" in
  initial) edits=(swap drop) ;;
  change) edits=(pred scope select) ;;
  *) exit 2 ;;
esac
for edit in "${edits[@]}";do
  tmp=$(mktemp -d "$out/$edit.XXXXXX")
  cp "$out/Elim.forms" "$tmp/"
  case "$edit" in
    swap) rule='90s/a head empty (a tail/a tail empty (a head/' ;;
    drop) rule='179s/(inside outerT)/(var language inner (new two outer tail))/' ;;
    pred) rule='131s/span negate/span (fn ((v B)) v)/' ;;
    scope) rule='276s/missBranch/foundBranch/' ;;
    select) rule='270s/old two B no/old two B yes/' ;;
  esac
  sed "$rule" "$out/Peel.forms" >"$tmp/Peel.forms"
  ! cmp -s "$out/Peel.forms" "$tmp/Peel.forms" || exit 1
  python3 scripts/forms-project.py emit "$tmp/Peel.forms" "$tmp/generated"
  if lake env bash -eu -c 'cd "$1/generated"; LEAN_PATH="$2:$LEAN_PATH" lean -j1 -EhasSorry AuthorFile_Peel.lean' _ "$tmp" "$out" >"$tmp/log" 2>&1;then
    echo "Unexpectedly accepted $edit" >&2
    exit 1
  fi
  echo "$edit"
  grep -Em1 '^AuthorFile_Peel[.]lean:[0-9]+:[0-9]+: error: (Type mismatch|Application type mismatch)' "$tmp/log"
done
