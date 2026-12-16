import AuthorFile_Trial

open SingleDraw SquareKit.Author Projects.P_Trial
open Projects.P_TapeExample (user_lhs user_rhs)

namespace ChangeIntent

theorem child (p : user_Input ()) (t : Word) :
    user_action () p t =
      (match p user_lhs Fin.elim0 t with
       | none => none
       | some (a, rest) => p user_rhs (fun _ => constant a) rest) := by
  change thenDo false 1 (p user_lhs) (p user_rhs) t = _
  unfold thenDo SingleDraw.after
  cases p user_lhs Fin.elim0 t with
  | none => rfl
  | some ar =>
    obtain ⟨a,r⟩ := ar
    change (do
      let (b, u) ← p user_rhs (fun _ => constant a) r
      pure (b, u)) = p user_rhs (fun _ => constant a) r
    cases p user_rhs (fun _ => constant a) r <;> rfl

def expected (x y : Word) : Command
  | a :: b :: tail => some (x ++ (([a] ++ y) ++ [b]), tail)
  | _ => none

theorem reference (x y t : Word) :
    evaluate user_first user_extended.direct user_program x y t = expected x y t := by
  match t with
  | [] | [_] | _ :: _ :: _ => rfl

theorem saved_stack (x y t : Word) (s : Tail) (z : TailState s) :
    run (assemble user_first user_extended.code user_program) x y t s z =
      (pack (expected x y t), z) := by
  rw [← reference x y t]
  exact correct user_extended user_program x y t s z

theorem installed (r : Request) : user_run r = (pack (expected r.left r.right r.tape), saved) :=
  saved_stack r.left r.right r.tape singleTail saved

end ChangeIntent
