#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
cp "$here"/{Bounded,ReadClock}.lean "$out/"
# Deliberately exclude the entire Lake path, even during import resolution.
lean=$(lean --print-prefix)/bin/lean
(
  cd "$out"
  export LEAN_PATH="$PWD"
  for m in Bounded ReadClock; do
    "$lean" -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
      { cat "$m.log"; exit 1; }
    "$lean" --deps "$m.lean" >"$m.deps"
  done
  cat ReadClock.log
  if printf 'import ReadClock\n#check Bounded.unfoldAt\n' |
      "$lean" --stdin >missing 2>&1; then exit 1; fi
  grep -i 'unknown identifier.*Bounded.unfoldAt' missing
)
lake build SquareKit.GuardedStreamExecution Examples.ConstantSheafStreams \
  Applications.Progress.Processors >"$out/build.log" 2>&1 ||
  { tail -15 "$out/build.log"; exit 1; }
bash "$here/../held/replay.sh" >"$out/held.log" 2>&1 ||
  { tail -15 "$out/held.log"; exit 1; }
held=$(sed -n '1s/^Evidence in //p' "$out/held.log")
cp "$here"/{Behaviors,Admission,InterpretClock,ClockExamples}.lean "$here/../guarded/Feedback.lean" "$out/"
mkdir "$out/scripts"
cp scripts/project_sources.py "$out/scripts/"
sed '1s/^import SquareApplications$/import ClockExamples/' ProofAudit.lean >"$out/ProofAudit.lean"
lake env bash -eu -s "$out" "$held" <<'RUN'
cd "$1"
export LEAN_PATH="$PWD:$2:$LEAN_PATH"
for m in Feedback Behaviors Admission InterpretClock ClockExamples ProofAudit; do
  lean -j2 -EhasSorry -o "$m.olean" "$m.lean" >"$m.log" 2>&1 ||
    { head -30 "$m.log"; exit 1; }
done
cat ClockExamples.log
grep -F '7 project modules.' ProofAudit.log
grep -F 'Proof audit PASSED' ProofAudit.log
if printf 'import ClockExamples\nopen Bounded\n#check clock.closable.ask (some ⟨installed Unit⟩) none .whole\n' |
    lean --stdin >wrong 2>&1; then exit 1; fi
grep -F 'Behavior Unit Reply' wrong
grep -F 'Behavior Command Reply' wrong
RUN
