#!/usr/bin/env bash
set -eu
old=$1
new=$2
exercise() {
  src=$1 dst=$2 key=$3 group=$4 side=$5 want=$6
  log="$new/$key-$group-$side-${dst##*/}.log"
  if lean -j1 -EhasSorry --run CheckHistory.lean "$src" "$dst" "$side" "$key" "$group" >"$log" 2>&1; then
    test "$want" = accepted || { cat "$log";exit 1; }
  else
    test "$want" != accepted || { cat "$log";exit 1; }
  fi
  grep -F "$want" "$log" || { cat "$log";exit 1; }
}
for side in ordinary proposal;do
  exercise "$old/via" "$new/shift" insert fill "$side" accepted
done
one() { exercise "$new/original" "$1" "$2" first ordinary "$3"; }
one "$old/twice" wrap accepted
one "$old/twice" extend accepted
one "$old/decoy" wrap 'destination differs'
one "$old/decoy" decoy accepted
one "$old/insert" insert accepted
one "$old/swap" swap accepted
for key in double outer free composed;do one "$new/$key" "$key" accepted;done
for key in left right;do one "$new/duplicate" "$key" accepted;done
one "$new/duplicate" ambiguous 'selection lost'
for key in erase replace;do one "$new/original" "$key" 'selection lost';done
one "$new/original" identity accepted
pred() { exercise "$new/predicate" "$new/$1" "$2" "$3" ordinary "$4"; }
pred rightOnly rightOnly pair accepted
pred swapUV swapUV pair accepted
pred larger larger pair 'destination differs'
for key in keepLeft keepRight; do
  pred under "$key" pair accepted
  pred badRight "$key" pair 'destination differs'
done
pred badRight newRight pair accepted
pred lost lost pair 'selection lost'
pred larger retarget revised accepted
pred badRight outside revised accepted
pred badRight inside revised 'destination differs'
