#!/usr/bin/env bash
set -euo pipefail
out=$1

expect_choice() {
  local key=$1 item=$2 expected=$3 side=${4:-ordinary} approval=${5:-$2}
  local log="$out/$key-$item-$side-$approval.log"
  if lean -j1 -EhasSorry --run Examine.lean "$key" "$out/$approval/draft.forms" "$out/$item" "$side" >"$log" 2>&1; then
    test "$expected" = accepted || { echo "unexpected success $log"; exit 1; }
  else
    test "$expected" != accepted || { cat "$log"; exit 1; }
  fi
  grep -Fq "$expected" "$log" || { cat "$log"; exit 1; }
  echo "$item $side $key approval=$approval $expected"
}

for side in ordinary proposal; do
  expect_choice first via accepted "$side"
  expect_choice endpoints change accepted "$side"
  expect_choice endpoints loose 'endpoints mismatch in demands #[3, 4]' "$side"
done
for item in swap insert twice decoy gone free; do
  expect_choice first "$item" 'draft changed' ordinary original
done
expect_choice first other 'first mismatch in demands #[3]'
expect_choice first swap 'first mismatch in demands #[3]'
expect_choice moved swap accepted
expect_choice shifted insert accepted
expect_choice shifted capture 'shifted mismatch in demands #[3]'
expect_choice first twice accepted
expect_choice copied twice accepted
expect_choice first decoy accepted
expect_choice copied decoy 'copied mismatch in demands #[3]'
expect_choice first free accepted
expect_choice first gone 'first mismatch'
