import Call
open SquareKit.Author Display

def executionProvider (_ : Word) : StackOf singleTail := ([], ())
def supply (w : Word) : StackOf singleTail := (w, ())
def outer (w : Word) : StackOf singleTail := supply w
theorem same_display : request outer [true,true] = expected [true,true] := (criterion ..).mpr rfl
#print axioms same_display

open Lean Elab Command in
run_cmd do
  for n in [``outer, ``supply, ``executionProvider] do
    let .defnInfo d ← getConstInfo n | throwError "no definition"
    IO.println (repr (← ofExcept (recordExpr (.defnInfo d))))
#eval request outer [true,true]
