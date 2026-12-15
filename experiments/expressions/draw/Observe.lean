import Relate

namespace SingleDraw
open SquareKit.Author Projects.P_TapeExample FirstOrderCompiler

def label : {a b : Ty} → Op a b → String
  | _, _, .next => "draw"
  | _, _, .finish _ => "finish"

def draws (t : user_Tree Bool) :=
  (StackMachine.listing label ((compile (StackMachine.target Op op)
    (assemble user_lang user_code t)).code [])).count "draw"

def observed (t : user_Tree Bool) (w : Word) :=
  (run (assemble user_lang user_code t) [] [true] w [] ()).1

def tapes : List Word := [[false,false],[false,true],[true,false],[true,true]]

def hits (t : user_Tree Bool) (w : Word) :=
  (tapes.map fun input => (observed t input).1).count (some w)

private theorem single : draws user_shared = 1 := by decide
private theorem double : draws user_twice = 2 := by decide
private theorem unused : draws user_skip = 1 := by decide
private theorem nested : draws user_nested = 2 := by decide

theorem shared_count : hits user_shared [false,true] = 0 := by decide
theorem twice_count : hits user_twice [false,true] = 1 := by decide

private theorem shared_residual :
    observed user_shared [false,false] = (some [false,false],some [false]) := by decide
private theorem twice_residual :
    observed user_twice [false,false] = (some [false,false],some []) := by decide
private theorem failed : observed user_skip [] = (none,none) := by decide
private theorem unused_success : observed user_skip [true] = (some [],some []) := by decide
private theorem captures_outer :
    observed user_nested [true,false] = (some [true,false,true],some []) := by decide
end SingleDraw
