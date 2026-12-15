import Examples.ProjectEntry

namespace PairIO
def parse (args : List String) : Except String Nat := do
  let x ← AuthorProject.parseOne args
  match x.toNat? with
  | some n => return n
  | none => throw "expected a natural number"

def display (xs : List (Nat × Nat)) := reprStr xs
end PairIO
