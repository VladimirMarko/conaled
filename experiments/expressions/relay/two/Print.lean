import AuthorFile_Route
import Route

open Shelf Segment

def bitWord : String → Word := fun t => t.toList.map (· == '1')

def view (s : Word) (x : Part s) : Option Word :=
  match x.observe with
  | .zero => none
  | .hit w _ => some w

def main (args : List String) : IO Unit := do
  let [w,u,v] := args | throw (IO.userError "three binary tokens")
  let s := bitWord w
  let a := mark s (bitWord u)
  let b := mark s (bitWord v)
  let f := fun x => suffix s x (mark s [false])
  let g := fun x => suffix s (mark s [true]) x
  let direct := Direct.link s f g a b
  let built := Projects.P_Route.user_link s f g a b
  IO.println (repr (view s direct, view s built))
