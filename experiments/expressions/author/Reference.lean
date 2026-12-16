import Ordinary
import Endpoint

open SingleDraw SquareKit.Author

namespace Reference

def program : Ordinary.Tree Bool :=
  Ordinary.save (Ordinary.cat Ordinary.take (.var true))
    (Ordinary.cat (.var (.inr false)) (Ordinary.cat (.var (.inl 0)) Ordinary.take))

def expected (x y : Word) : Command
  | a :: b :: tail => some (x ++ (([a] ++ y) ++ [b]), tail)
  | _ => none

theorem answer (x y t : Word) (s : Tail) (z : TailState s) :
    run (assemble Ordinary.sig Ordinary.code program) x y t s z =
      (pack (expected x y t), z) := by
  have h := Ordinary.execute program x y t s z
  unfold Exact at h
  rw [h]
  match t with
  | [] | [_] | _ :: _ :: _ => rfl

end Reference

def main (args : List String) : IO Unit := do
  let r ← IO.ofExcept (readWords args)
  IO.println (display (invoke (assemble Ordinary.sig Ordinary.code Reference.program) r))
