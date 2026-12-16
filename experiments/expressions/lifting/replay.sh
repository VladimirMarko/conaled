#!/usr/bin/env bash
set -euo pipefail
kit=$(realpath "$(dirname "$0")")
bash "$kit/original.sh"
(cd "$kit" && sed s/Registers/Revised/g helped/Proof.forms | cmp - helped/Open.forms)
out=$(mktemp -d)
echo "Authors in $out"
cp -r "$kit/lean" "$out/lean"
cp experiments/expressions/fresh/kit/Starter.lean "$kit/ArithmeticCheck.lean" "$out/lean/"
lake env bash -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for f in Starter ArithmeticCheck Law Main Control Agreement Quotes Embed QuoteEntry QuoteChecks Replay Transfer;do
    lean -j1 -EhasSorry -o "$f.olean" "$f.lean"
  done' _ "$out/lean"
for route in plain helped;do
  d=$out/$route
  cp -r "$kit/$route" "$d"
  cp experiments/expressions/fresh/kit/Starter.lean scripts/InspectEntry.lean "$kit/ArithmeticCheck.lean" "$d/"
  mods=(Starter ArithmeticCheck)
  if [ "$route" = helped ];then
    cp "$kit/Lifting.lean" "$d/"
    mods+=(Lifting Registers Terms)
    file=Client
  else
    file=Control
  fi
  compile() {
    lake env bash -eu -c '
      cd "$1"
      shift
      export LEAN_PATH="$PWD:$LEAN_PATH"
      for f;do
        lean -j1 -EhasSorry -o "$f.olean" "$f.lean" >"$f.log" 2>&1 || { head -20 "$f.log"; exit 1; }
      done' _ "$d" "$@"
  }
  compile "${mods[@]}"
  LEAN_PATH="$d" python3 scripts/forms-project.py emit "$d/$file.forms" "$d/gen"
  cp "$d/gen/"*.lean "$d/"
  mapfile -t generated <"$d/gen/order"
  if [ "$route" = helped ];then generated+=(Controls);fi
  compile "${generated[@]}" Agreement
  lake env bash -eu -c '
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    read -r name <selection
    lean --run InspectEntry.lean selection "$2" "$name"' _ "$d" "AuthorFile_$file"
  emit() {
    local name=$1 f
    LEAN_PATH="$d" python3 scripts/forms-project.py emit "$d/$name.forms" "$d/$name"
    while read -r f;do
      if [ -f "$d/$f.lean" ];then
        cmp "$d/$name/$f.lean" "$d/$f.lean"
      else
        cp "$d/$name/$f.lean" "$d/"
        compile "$f"
      fi
    done <"$d/$name/order"
  }
  inspect() {
    lake env bash -eu -c '
      cd "$1"
      export LEAN_PATH="$PWD:$LEAN_PATH"
      read -r name <"$2"
      lean --run InspectEntry.lean "$2" "$3" "$name"' _ "$d" "$1" "AuthorFile_$2"
  }
  if [ "$route" = helped ];then
    compile Revised Quoting
    emit Quoted
    emit Rebuilt
    compile Evidence
    inspect quoted.names Quoted
    inspect migrated.names Quoted
    inspect rebuilt.names Rebuilt
    if LEAN_PATH="$d" python3 scripts/forms-project.py check "$d/BadSibling.forms" >"$d/bad.log" 2>&1;then
      echo 'Unexpected sibling reference accepted' >&2
      exit 1
    fi
    # A later formula error alone gives no evidence about sibling scope.
    grep -E -A7 '^AuthorFile_BadSibling[.]lean:[0-9]+:[0-9]+: error: Application type mismatch' "$d/bad.log" |
      grep -Fx '  SquareKit.Author.slot Revised.sig user_right (SquareKit.Author.earlier P_Client.user_two user_left user_a)'
  else
    cp "$kit/Compute.lean" "$d/"
    compile Compute
    emit Calculate
    compile Execution
    emit Transport
    inspect quote-selection Quote
    inspect moved-selection Transport
  fi
  compile Transfer
done
bash "$kit/probes.sh" "$out"
