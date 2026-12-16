import AuthorFile_Trial

open SingleDraw SquareKit.Author Projects.P_Trial
open Projects.P_TapeExample (user_lhs user_rhs)

namespace Mistake

def ignoreSlot (x : Word) : user_Input () :=
  Fin.cases (fun _ => draw) (Fin.cases (fun _ => constant x) (fun i => Fin.elim0 i))

theorem extra_bit (x t : Word) (a : Bool) :
    user_action () (ignoreSlot x) (a :: t) ≠ some (x, t) := by
  change some (a :: x, t) ≠ some (x, t)
  simp

def observed (x y : Word) : Command
  | a :: b :: tail => some (([a] ++ y) ++ (x ++ [b]), tail)
  | _ => none

theorem installed (r : Request) :
    user_run r = (pack (observed r.left r.right r.tape), saved) := by
  have h := user_law r
  change user_run r = (pack (evaluate user_first user_extended.direct user_program
    r.left r.right r.tape), saved) at h
  rw [h]
  rcases r with ⟨x, y, t⟩
  match t with
  | [] | [_] | _ :: _ :: _ => rfl

theorem overlap : user_run ⟨[false], [false], [false,false,true]⟩ =
    (pack (some ([false,false,false,false], [true])), saved) := by
  rw [installed]
  rfl

theorem mismatch : user_run ⟨[true,false], [false,true], [false,true,true,false]⟩ ≠
    (pack (some ([true,false,false,false,true,true], [true,false])), saved) := by
  rw [installed]
  intro h
  have bad := congrArg (fun v : Reply => v.1.1) h
  change some [false,false,true,true,false,true] = some [true,false,false,false,true,true] at bad
  contradiction

end Mistake
