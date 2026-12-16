#!/usr/bin/env bash
set -euo pipefail
python3 "$(dirname "$0")/probes.py" "$1"
lake env bash -eu -c '
for dir in "$1"/{lean,plain,helped};do
  (
    cd "$dir"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    for file in Probe*.lean;do
      lean -j1 -EhasSorry -o "${file%.lean}.olean" "$file" >"$file.log" 2>&1 ||
        { head -14 "$file.log";exit 1; }
      echo "$dir $file $(grep -c "private theorem" "$file")"
    done
  )
done' _ "$1"
