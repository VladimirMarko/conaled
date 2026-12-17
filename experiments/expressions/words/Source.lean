import Order

namespace Segment
open FirstOrderCompiler

def requested : Expr := .app .c (.app .a .b)

theorem requested_run (k : Provider) (s x y z : Word) (t : List Ty)
    (tail : StackMachine.Stack (Summary s) t) :
    execute k requested s (read s x) (read s y) (read s z) t tail =
      (read s (z ++ (x ++ y)), tail) :=
  projected k requested s x y z t tail

end Segment
