import Observe
import Ordinary
import Applications.Stack.Assembly

open SquareKit.Author AuthorText NamedTrial

theorem same_program : ordinaryChosen = chosen := rfl

@[noinline] def timeCode (plan : ScopedFamily.Plan) : IO Unit := do
  let x : Word := [false]
  let y : Word := [true,true,true]
  let z := pushTail [true,false]
  let start ← IO.monoNanosNow
  let t := plan.code
  let lowered ← IO.monoNanosNow
  let p := StackMachine.Assembly.emit t singleTail
  let assembled ← IO.monoNanosNow
  let (v,tail) := StackMachine.run (binaryMeaning Word appendWord) p (((),x,y),z)
  let ran ← IO.monoNanosNow
  unless v == user_direct user_example x y && v.length == (SelectedRows.user_example.result : Nat) && tail.1 == z.1 do
    throw (IO.userError "wrong word, length or saved stack")
  IO.println s!"lower {lowered-start} emit {assembled-lowered} run {ran-assembled} result {v.length}"

#eval timeCode SuppliedLaw.plan
