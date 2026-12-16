import Change
import Reference

open SingleDraw SquareKit.Author Projects.P_Trial

namespace ChangeIntent

theorem agrees (x y t : Word) (s : Tail) (z : TailState s) :
    run (assemble user_first user_extended.code user_program) x y t s z =
      run (assemble Ordinary.sig Ordinary.code Reference.program) x y t s z :=
  (saved_stack x y t s z).trans (Reference.answer x y t s z).symm

end ChangeIntent
