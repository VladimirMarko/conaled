import Examples.BindingLibrary
import Examples.ProjectEntry
namespace Starter
abbrev Word := List Bool
abbrev Small := Type
abbrev Truth := Prop
abbrev Equal (A : Type) (x y : A) := x = y
theorem same (A : Type) (x : A) : Equal A x x := rfl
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

end Starter
