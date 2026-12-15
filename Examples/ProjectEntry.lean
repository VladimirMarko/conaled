namespace AuthorProject

def parseOne : List String → Except String String
  | [x] => .ok x
  | _ => .error "expected one argument"

def showOne (x : String) := x

structure Entry (A B : Type) where
  execute : A → B
  spec : A → B → Prop
  correct : ∀ a, spec a (execute a)
  parse : List String → Except String A
  display : B → String

def run (entry : Entry A B) (args : List String) : IO UInt32 := do
  match entry.parse args with
  | .error why =>
    IO.eprintln why
    return 1
  | .ok x =>
    IO.println (entry.display (entry.execute x))
    return 0

end AuthorProject
