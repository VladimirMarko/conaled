import AuthorFile_Trial

open SingleDraw SquareKit.Author Projects.P_Trial
open Projects.P_TapeExample (user_lhs user_rhs)

namespace TrialIntent

theorem child (p : user_Input ()) (t : Word) :
    user_action () p t =
      (do
        let (a, rest) ← p user_rhs Fin.elim0 t
        let (b, tail) ← p user_lhs (fun _ => constant a) rest
        pure (a ++ b, tail)) := by
  rfl

def expected (x : Word) : Command
  | a :: b :: tail => some (a :: b :: a :: x, tail)
  | _ => none

theorem reference (x y t : Word) :
    evaluate user_first user_extended.direct user_program x y t = expected x t := by
  match t with
  | [] | [_] | _ :: _ :: _ => rfl

theorem saved_stack (x y t : Word) (s : Tail) (z : TailState s) :
    run (assemble user_first user_extended.code user_program) x y t s z =
      (pack (expected x t), z) := by
  rw [← reference x y t]
  exact correct user_extended user_program x y t s z

theorem installed (r : Request) : user_run r = (pack (expected r.left r.tape), saved) :=
  saved_stack r.left r.right r.tape singleTail saved

end TrialIntent
