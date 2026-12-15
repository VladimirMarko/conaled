import Query
import Ordinary
import Applications.Stack.Assembly

open SquareKit.Author AuthorText Ordered

theorem same_program : ordinaryChosen = chosen := rfl

def compareAll (p : ScopedFamily.Plan) : IO Unit := do
  let z := pushTail [true,false]
  let code := StackMachine.Assembly.emit p.code singleTail
  for (x,y) in [([false],[true]),([true,false],[false,true,true]),([],[]),([],[false]),([true],[])] do
    let (v,tail) := StackMachine.run (binaryMeaning Word appendWord) code (((),x,y),z)
    let indexed := view (fun _ => (1 : Nat)) x y
    unless v == user_direct user_example x y && v.length == indexed.info.width && tail.1 == z.1 do
      throw (IO.userError "wrong word, length or saved stack")
    for i in [:v.length+2] do
      unless (indexed.get i).1 == v[i]? do throw (IO.userError s!"letter {i}")
    IO.println s!"manual {x.length} {y.length} {v.length}"

#eval compareAll SuppliedLaw.plan
