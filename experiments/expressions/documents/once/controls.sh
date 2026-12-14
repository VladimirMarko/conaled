# The negative cases run against the same reader and generated programs as replay.sh.
set -eu
d=experiments/expressions/documents/once
out=$1/doc
for log in "$1/doc/packed/Authored.log" "$1/style/packed/Styled.log"; do
  sed -n '/^theorem AuthorText.user_joined /,/^.*user_safeScope.*axioms/p' "$log" >"$log.wrappers"
  for expected in user_seqIntro 'user_ok user_p' 'user_ok user_q' 'user_joined user_p user_q' \
                  user_scopeIntro 'user_localized user_p'; do
    grep -Fq "$expected" "$log.wrappers" ||
      { echo "Missing $expected in $log.wrappers"; exit 1; }
  done
  if grep -Eq '⋯|\._proof_' "$log.wrappers"; then echo "Hidden proof in $log.wrappers"; exit 1; fi
done
grep -Fq 'user_h user_stamp user_stampIntro' "$1/style/auto/Styled.log"
grep -Fq 'user_h user_stamp (user_ok user_safeStamp)' "$1/style/packed/Styled.log"
reject() {
  local log=$1 expected=$2
  shift 2
  if "$@" >"$out/$log.log" 2>&1; then echo "unexpected success in $log"; exit 1; fi
  grep -Fiq "$expected" "$out/$log.log" || { tail -20 "$out/$log.log"; exit 1; }
  echo "Rejected $log"
}
reject higher-order "expected a constructor application" python3 "$d/intro.py" "$d/doc/plan" "$d/doc/unsupported.forms"
reject stale "stale translation" python3 scripts/forms.py replay "$out/choice/input.forms" "$out/plan/Authored.lean"
for route in plan choice; do
  sed -n '/^theorem AuthorText.user_trialProof /,/^.*user_trialProof.*axioms/p' \
    "$out/$route/Authored.log" >"$out/$route/proof"
done
grep -q user_scopeIntro "$out/plan/proof"
grep -q user_otherIntro "$out/choice/proof"
sed 's/reason)/missingExport)/' "$out/packed/input.forms" >"$out/lost.forms"
reject import "unknown name reason" python3 scripts/forms.py emit "$out/lost.forms"
sed 's/(scopeIntro marked /(copyIntro marked /' "$out/auto/input.forms" >"$out/wrong.forms"
reject mismatched "type mismatch" python3 scripts/forms.py check "$out/wrong.forms"
# Both claims hold for an edited program. Its syntax is different.
printf '%s\n' 'import Recover' 'open AuthorText EditComparison DocumentEdit' \
  'example : recover user_flat = trial := rfl' >"$out/plan/Wrong.lean"
reject tree "type mismatch" lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$PWD/..:$LEAN_PATH"
  lean -j1 -EhasSorry Wrong.lean
' _ "$out/plan"
