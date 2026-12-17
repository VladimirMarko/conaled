import Installed

namespace Segment
open FirstOrderCompiler

def direct (x y : Word) := y ++ x ++ y ++ x ++ y

theorem repaired (x y z : Word) : submitted.word x y z = direct x y := by
  simp [submitted, Expr.word, Expr.fold, direct, List.append_assoc]

theorem transferred (k : Provider) (s x y z : Word)
    (t : List Ty) (tail : StackMachine.Stack (Summary s) t) :
    execute k submitted s (read s x) (read s y) (read s z) t tail =
      (read s (direct x y),tail) := by
  rw [projected, repaired]

end Segment
