#!/usr/bin/env bash
# Run under lake env from the repository root with a trusted replay directory.
set -euo pipefail
out=$(realpath "$1")
provider=$(cat "$2")
case $provider in twin|rapid) ;; *) echo "expected twin or rapid" >&2; exit 2;; esac
module=StreamRequest
case $3 in
  run) query="#eval Reading.execute .$provider";;
  cost) query="#eval Reading.prices .$provider";;
  explain)
    echo "left sum step (eligible, next from (0,1), next from (1,0))"
    query="#eval Reading.evidence .$provider";;
  derive)
    module=StreamBridge
    if [[ $provider == twin ]]; then
      query=$'#print ClockLaw.witness\n#check ClockLaw.eligible\n#check ClockLaw.interrupted\n#check ClockLaw.agreement'
    else
      query=$'#check ClockLaw.obstruction\n#check ClockLaw.fallback'
    fi;;
  alternate)
    if [[ $provider == rapid ]]; then
      echo "left sum step fails. No dial selected for this provider." >&2
      exit 3
    fi
    module=StreamBridge
    query=$'#check ClockLaw.external\n#eval ClockLaw.alternate';;
  *) echo "expected run, cost, explain, derive or alternate" >&2; exit 2;;
esac
evidence() { sed -n '1s/^Evidence in //p' "$1"; }
typed=$(evidence "$out/typed.log")
base=$(evidence "$typed/emitted.log")
fusion=$(evidence "$base/fusion.log")
held=$(evidence "$fusion/held.log")
export LEAN_PATH="$out:$typed:$base:$fusion:$held:$LEAN_PATH"
printf 'import %s\n%s\n' "$module" "$query" | lean -j2 --stdin
