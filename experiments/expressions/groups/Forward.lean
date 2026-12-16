import Feedback

namespace Forward
open SquareKit.GuardedStreams

abbrev lift {A B : Type} (f : A → B) (s : Stream A) := Feedback.lift f s

theorem accumulated (s : Stream Nat) (seed : Nat) :
    Feedback.result (.delay 0 (.zip Nat.add (.ref s) .recur)) rfl seed =
      fun n => ((List.range n).map s).sum :=
  Feedback.accumulated s seed

end Forward
