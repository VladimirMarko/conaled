import Project
import Bridge
namespace WordVM
open SquareKit.Author StackMachine FirstOrderCompiler AuthorText

def executable :=
  (compile (target _ (binaryMeaning Word appendWord)) (user_lower user_example)).code singleTail

theorem link (x y w : Bits) :
    request (emit executable) x y w = some ((((x ++ y) ++ x) ++ (x ++ y)), w) := by
  have h : StackMachine.run (binaryMeaning Word appendWord) executable
      (((), x, y), pushTail w) = (((x ++ y) ++ x) ++ (x ++ y), pushTail w) :=
    user_checked singleTail x y (pushTail w)
  have e := run_emit executable (((),x,y), pushTail w)
  rw [h] at e
  dsimp only [request]
  rw [show (Data.pair .unit (.pair (.bits x) (.bits y)), [Data.bits w]) =
    state (a := .prod .unit (.prod .base .base)) (s := singleTail) (((),x,y),pushTail w) from rfl]
  erw [e]
  rfl

end WordVM
