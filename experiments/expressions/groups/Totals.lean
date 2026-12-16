import Feedback

namespace Totals
open SquareKit.GuardedStreams Feedback

private def body (s : Stream Nat) : Code Nat :=
  .delay 0 (.zip Nat.add (.ref s) .recur)

def running (s : Stream Nat) := result (body s) rfl 0

theorem law (s : Stream Nat) :
    running s = fun n => ((List.range n).map s).sum :=
  accumulated s 0

end Totals
