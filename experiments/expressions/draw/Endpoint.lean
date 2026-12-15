import Interface
import Examples.ProjectWords

namespace SingleDraw
open SquareKit.Author

structure Request where
  left : Word
  right : Word
  tape : Word

def readWords : List String → Except String Request
  | [a,b,t] =>
    match ScopedWords.parseWord a, ScopedWords.parseWord b, ScopedWords.parseWord t with
    | some x, some y, some w => .ok ⟨x,y,w⟩
    | _, _, _ => .error "expected bit words"
  | _ => .error "expected two open values and a tape"

def saved : TailState singleTail := (some [true,true], ())

abbrev Reply := (Cell × Cell) × TailState singleTail

def invoke (c : Machine) (r : Request) : Reply :=
  run c r.left r.right r.tape singleTail saved

def matchesInput (p : Command) (r : Request) (v : Reply) :=
  v = (pack (p r.tape),saved)

def display : Reply → String
  | ((none,none),(some z,_)) => s!"exhausted, saved {ScopedWords.display z}"
  | ((some x,some t),(some z,_)) =>
    s!"word {ScopedWords.display x}, tape {ScopedWords.display t}, saved {ScopedWords.display z}"
  | _ => "invalid packet"

end SingleDraw
