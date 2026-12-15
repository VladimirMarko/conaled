import Supplier
namespace WordVM
def parseBits (s : String) : Option Bits :=
  if s == "-" then some []
  else if s.isEmpty then none
  else s.toList.mapM fun c =>
    match c with
    | '0' => some false
    | '1' => some true
    | _ => none

def display (w : Bits) :=
  if w.isEmpty then "-" else String.ofList (w.map fun b => if b then '1' else '0')

def invoke (args : List String) : Option String := do
  let [a,b,c] := args | none
  let (word, saved) ← call (← parseBits a) (← parseBits b) (← parseBits c)
  return display word ++ " " ++ display saved

end WordVM

def main (args : List String) : IO UInt32 := do
  match WordVM.invoke args with
  | some s => IO.println s; return 0
  | none => IO.eprintln "expected three bit words, - for empty"; return 1
