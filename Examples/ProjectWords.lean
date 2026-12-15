import Examples.WordLibrary
open SquareKit.Author
namespace ScopedWords

def parseWord (s : String) : Option Word :=
  if s == "-" then some []
  else if s.isEmpty then none
  else s.toList.mapM fun c =>
    match c with
    | '0' => some false
    | '1' => some true
    | _ => none

def display (w : Word) :=
  if w.isEmpty then "-" else String.ofList (w.map fun b => if b then '1' else '0')

def parsePair : List String → Except String (Word × Word)
  | [x,y] =>
    match parseWord x, parseWord y with
    | some a, some b => .ok (a,b)
    | _, _ => .error "expected bit words"
  | _ => .error "expected two bit words"

def displayResult (v : Word × StackOf singleTail) :=
  s!"result {display v.1}\nsaved {display v.2.1}"

end ScopedWords
