import Result
import CutOpen

namespace FirstOne
open Starter

open Peel in
def subjectY : Word :=
  eval (valuation ([true],[false]))
    (cut (.var Free.y) (cat (.var (.inl 0)) (.var (.inr Free.x))) (.var (.inl 0)))

open Projects.P_Peel in
def localY : Word :=
  user_run Bool (user_values [true] [false])
    (user_cut Bool (SquareKit.Author.slot user_language Bool true) user_missBranch user_foundBranch)

theorem failure_order :
    subjectY = [false,true] ∧ localY = [false,true] ∧
    CutOpen.applyTo CutOpen.subjectFirst = [false,true] ∧
    CutOpen.applyTo CutOpen.outerFirst = [true,false] := ⟨rfl, rfl, CutOpen.both⟩

#print axioms failure_order
end FirstOne
