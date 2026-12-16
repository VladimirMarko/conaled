#!/usr/bin/env bash
# Compare a Lean name opened by export with the absolute lookup emitted by forms-project.
set -eu
mkdir "$1/alias"
cd "$1/alias"
export LEAN_PATH="$PWD:$LEAN_PATH"
cat > Alias.lean <<'END'
import Feedback
namespace Public
export Feedback (agrees)
end Public
END
lean -j1 -EhasSorry -o Alias.olean Alias.lean
printf 'import Alias\n#check @Public.agrees\n' >Relative.lean
lean -j1 -EhasSorry Relative.lean >relative.log
printf 'import Alias\n#check @_root_.Public.agrees\n' >Absolute.lean
if lean -j1 -EhasSorry Absolute.lean >absolute.log 2>&1;then exit 1;fi
grep -F 'Unknown identifier `_root_.Public.agrees`' absolute.log
