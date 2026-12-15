import Compare
import Examples.ProjectWords

open SquareKit.Author AuthorText StackMachine FirstOrderCompiler

namespace ScopedWords

def mnemonic : Instr (SquareKit.FiniteTheory.Op binarySig) a s b t → String
  | .primitive (.call _ _) => "append"
  | .terminal => "unit"
  | .dup => "dup"
  | .fst => "fst"
  | .snd => "snd"
  | .swap => "swap"
  | .push => "push"
  | .pop => "pop"

def listing : Program (SquareKit.FiniteTheory.Op binarySig) a s b t → List String
  | .nil => []
  | .cons i p => mnemonic i :: listing p

def code := user_lower user_example
def executable :=
  (compile (target _ (binaryMeaning Word appendWord)) code).code singleTail

theorem result (x y saved : Word) :
    StackMachine.run (binaryMeaning Word appendWord) executable (((),x,y),pushTail saved) =
      (((x ++ y) ++ x) ++ (x ++ y),pushTail saved) :=
  user_checked singleTail x y (pushTail saved)

def evaluate (x y : Word) : IO Unit := do
  let (out,z) := StackMachine.run (binaryMeaning Word appendWord) executable
    (((),x,y),pushTail [true,true])
  IO.println s!"instructions {String.intercalate " " (listing executable)}"
  IO.println s!"result {display out}"
  IO.println s!"saved {display z.1}"

end ScopedWords

def main (args : List String) : IO UInt32 := do
  if let ["example",a,b] := args then
    if let (some x, some y) := (ScopedWords.parseWord a, ScopedWords.parseWord b) then
      ScopedWords.evaluate x y
      return 0
  IO.eprintln "expected example and two bit words (use - for the empty word)"
  return 1
