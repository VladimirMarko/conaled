import Observe
import Applications.Resources.FirstOrderSharing

namespace SingleDraw
open FirstOrderCompiler Projects.P_TapeExample SquareKit.Author

def readOnce : Machine := .prim .next (.var .here)

def repeatInput (share : Bool) : Machine :=
  .prim (.finish true) (if share then readOnce.sharePair else .pair readOnce readOnce)

theorem same_input (ρ : Store Layout) :
    eval op (repeatInput true) ρ = eval op (repeatInput false) ρ :=
  congrArg (op (.finish true)) (Term.eval_sharePair op readOnce ρ)

private theorem sharing_control :
    let calls := fun c : Machine =>
      (StackMachine.listing label ((compile (StackMachine.target Op op) c).code [])).count "draw"
    calls (repeatInput true) = 1 ∧ calls (repeatInput false) = 2 ∧
    (run (repeatInput false) [] [true] [false,true] [] ()).1 = (some [false,false],some [true]) ∧
    observed user_twice [false,true] = (some [false,true],some []) := by decide

def short (t : user_Tree Bool) :=
  ([[],[false],[true]] : List Word).map (observed t)

private theorem exhaustion :
    let fail : Cell × Cell := (none,none)
    short user_shared = [fail,(some [false,false],some []),(some [true,true],some [])] ∧
    short user_skip = [fail,(some [],some []),(some [],some [])] ∧
    short user_nested = [fail,fail,fail] ∧ short user_twice = [fail,fail,fail] := by decide

private theorem table :
    tapes.map (hits user_shared) = [2,0,0,2] ∧ tapes.map (hits user_twice) = [1,1,1,1] := by decide

#eval tapes.map fun t => (t, observed user_shared t, observed user_twice t)
end SingleDraw
