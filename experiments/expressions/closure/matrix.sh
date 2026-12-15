#!/usr/bin/env bash
# Run under lake env. Mix generations only inside a new disposable directory.
set -euo pipefail
d=$(mktemp -d)
echo "Evidence in $d"
cd "$d"
export LEAN_PATH="$d:$LEAN_PATH"
compile_module() {
  lean -j1 -EhasSorry -o "$1.olean" -c "$1.c" "$1.lean" >"$1.log" || { cat "$1.log";exit 1; }
  leanc -c "$1.c" -o "$1.o"
}
cat >Color.lean <<'LEAN'
class Shade where
  value : String
instance soft : Shade where
  value := "soft"

@[noinline] def special [Shade] (x : String) : String :=
  if x == "x" && Shade.value == "soft" then "old" else Shade.value

@[noinline, nospecialize] def late [Shade] (x : String) : String :=
  if x == "x" && Shade.value == "soft" then "old" else Shade.value

@[noinline] def ordinary (f : String → String) (x : String) : String :=
  if f x == "x" then "old" else f x

@[noinline, specialize] def early (f : String → String) (x : String) : String :=
  if f x == "x" then "old" else f x

@[inline] def eager (x : String) : String :=
  if x == "x" then "old" else x
LEAN
build_client() {
 cat >"$1.lean" <<LEAN
import Color
def $2 (x : String) : List String :=
  [special x, late x, ordinary id x, early id x, eager x]
LEAN
 compile_module "$1"
}
compile_module Color
build_client Earlier prior
sed -i 's/"old"/"new"/g' Color.lean
compile_module Color
build_client Later recent
check_readings() {
  local tag=$1
  shift
  local objs=(Color.o)
  local calls=direct
  : > Main.lean
  for m in "$@";do
    echo "import $m" >>Main.lean
    objs+=("$m.o")
    case $m in
      Earlier) calls="$calls prior";;
      Later) calls="$calls recent";;
    esac
  done
  if [[ $# == 0 ]];then echo 'import Color' >>Main.lean;fi
  cat >>Main.lean <<'LEAN'
set_option trace.Compiler.specialize.step true
set_option trace.Compiler.specialize.candidate true
def direct (x : String) : List String :=
  [special x, late x, ordinary id x, early id x, eager x]
LEAN
  for call in $calls;do
    echo "theorem ${call}_now : $call \"x\" = [\"new\",\"new\",\"new\",\"new\",\"new\"] := rfl" >>Main.lean
  done
  echo "def main : IO Unit := do" >>Main.lean
  for call in $calls;do
    echo "  IO.println (\"$call \" ++ String.intercalate \",\" ($call \"x\"))" >>Main.lean
  done
  echo '#eval main' >>Main.lean
  compile_module Main
  grep -E '^(direct|prior|recent) ' Main.log >"$tag.eval"
  sed -i '/^#eval main/d' Main.lean
  cp Main.lean "$tag.source"
  mkdir "$tag"
  cp Main.olean Color.olean "$tag/"
  for m in "$@"; do cp "$m.olean" "$tag/"; done
  cp Main.log "$tag.trace"
  compile_module Main
  lean -j1 -EhasSorry --run Main.lean >"$tag.full"
  grep -E '^(direct|prior|recent) ' "$tag.full" >"$tag.interpreted"
  diff -u "$tag.eval" "$tag.interpreted"
  leanc "${objs[@]}" Main.o -o exe
  ./exe >"$tag.native"
  case $tag in
    stale|reverse) direct=old,new,new,old,new;;
    *) direct=new,new,new,new,new;;
  esac
  for call in $calls;do
    result=new,new,new,new,new
    if [[ $call == direct ]];then result=$direct;fi
    if [[ $call == prior && $tag != rebuild ]];then result=old,new,new,old,old;fi
    echo "$call $result"
  done >"$tag.want"
  diff -u "$tag.want" "$tag.interpreted"
  echo "$tag"
  cat "$tag.interpreted"
  diff -u "$tag.interpreted" "$tag.native"
}
check_readings alone
check_readings stale Earlier
check_readings fresh Later
check_readings forward Earlier Later
check_readings reverse Later Earlier
for op in special early;do
  grep -qF "cached: $op._at_.recent." forward.trace
  grep -qF "cached: $op._at_.prior." reverse.trace
done
build_client Earlier prior
check_readings rebuild Earlier
