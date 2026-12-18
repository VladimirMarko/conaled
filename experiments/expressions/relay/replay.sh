#!/usr/bin/env bash
set -euo pipefail
here=$(realpath "$(dirname "$0")")
out=$(mktemp -d)
echo "Evidence in $out"
(cd "$here"; sha256sum --check --quiet freeze)
lake build Examples.FactorLibrary >"$out/build.log" 2>&1 || { tail "$out/build.log"; exit 1; }
for v in base one two; do
  root="$out/$v"
  mkdir -p "$root/lib"
  python3 -B scripts/forms-project.py emit "$here/$v/Route.forms" "$root/gen"
  cp "$root/gen/AuthorFile_Route.lean" "$here/base/"{Archive,Journal,Print}.lean "$root/lib/"
  cp "$here/$v/"*.lean "$root/lib/"
  cp "$here/submit" "$root/"
  echo "$PWD" >"$root/repo"
done
cp "$here/../roles/"{Summary,Visibility,General}.lean "$out/base/lib/"
export out here
lake env bash -eu <<'RUN'
repo=$PWD
build() {
  local n
  for n;do
    lean -j1 -EhasSorry -o "$n.olean" "$n.lean" >"$n.log" 2>&1 ||
      { tail -24 "$n.log"; exit 1; }
  done
}
audit() {
  mkdir scripts
  cp "$repo/scripts/project_sources.py" scripts/
  { printf 'import %s\n' "$@"; tail -n+2 "$repo/ProofAudit.lean"; } >ProofAudit.lean
  build ProofAudit
  grep -E '^Proof audit:|^Proof audit PASSED' ProofAudit.log
}
for v in base one two; do
  (
    cd "$out/$v/lib"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    if [ "$v" = base ];then
      build Summary Visibility General
    else
      cp "$out/base/lib/"{Summary,Visibility,General}.olean ./
    fi
    build Parts Archive Journal Route AuthorFile_Route Print
    case "$v" in
      base) build Start; audit Start Print General;;
      one) build Law; audit Law Archive Journal Print;;
      two)
        grep -F 'Shelf.beta` has been deprecated' Archive.log
        build Frames Law Control
        audit Control Archive Journal Print
        if lean -j1 "$here/base/Print.lean" >old.log 2>&1;then exit 1;fi
        grep -Fm1 'Unknown constant `Shelf.Part.zero`' old.log
        if lean -j1 "$here/one/Law.lean" >previous.log 2>&1;then exit 1;fi
        grep -Fm1 'Unknown identifier `frame_of_eq`' previous.log
        ;;
    esac
    python3 "$here/check.py" "$v"
    if [ "$v" != base ];then
      python3 "$here/guide.py"
      cp "$here/$v/window" ..
      for a in names text equation sample;do
        mkdir "../$a"
        cp "$a" "../$a/aid"
        cp "$here/guide" "$here/$v/request" "../$a/"
        prior=base; if [ "$v" = two ];then prior=one;fi
        cp "$here/$prior/Route."{lean,forms} "../$a/"
      done
    fi
  )
done
grep -Fx "lower s (mark s a) (mark s b) = mark s (a ++ b)" "$out/one/lib/equation"
grep -Fx "lower s (mark s a) (mark s b) = mark s (b ++ a)" "$out/two/lib/equation"
export LEAN_PATH="$out/two/lib:$LEAN_PATH"
mkdir "$out/proof"
cd "$out/proof"
cp "$here/proof/"{tool,guide,index} ./
echo "$repo" >repo
lean -j1 "$here/proof/Index.lean" >available
sed -e '1i Parts' -e '/^Shelf.frame_of_eq/i Frames' -e '/^Segment.all_windows/i General' -e '/^List.append/i Init' available | diff -u index -
cp "$here/proof/Failed.in" Failed.lean
if lean -j1 -EhasSorry Failed.lean >history 2>&1;then exit 1;fi
grep -F 'Type mismatch' history
for mode in Clean Repair Guided;do
  (
    mkdir "$mode"; cd "$mode"
    cp "$here/proof/$mode.lean" Goal.lean
    export LEAN_PATH="$PWD:$LEAN_PATH"
    build Goal
    printf 'import Goal\n#print Cancellation.recover\n' | lean -j1 --stdin >proof
    grep -q frame_of_eq proof
    grep -q test_exact proof
    audit Goal
  )
done
mkdir starter
cp "$here/proof/Goal.in" starter/Goal.lean
cp guide starter/
touch starter/assist
RUN
(cd "$out/proof/starter"
 if bash ../tool suggest >suggestions 2>&1;then exit 1;fi
 grep -F 'exact alpha_mark' suggestions
 grep -F 'exact frame_of_eq' suggestions
 grep -F 'could not close the goal' suggestions)
