import Contract

namespace ChangeTrial
open SquareKit.Author

def expectedPrivate (w : Word) : Word := w.tail ++ [false]

def expectedPublic (w : Word) : Word := w ++ [false, true]

theorem private_empty : expectedPrivate [] = [false] := rfl

theorem private_cons (x : Bool) (xs : Word) :
    expectedPrivate (x :: xs) = xs ++ [false] := rfl

theorem public_append (w : Word) :
    expectedPublic w = (w ++ [false]) ++ [true] := by
  rw [List.append_assoc]
  rfl

theorem order_control :
    project expectedPrivate expectedPublic [false, true] = [false, false, true] ∧
    project expectedPrivate expectedPublic [true, false] = [true, false] ∧
    project expectedPrivate expectedPublic [false, true] ≠
      project expectedPrivate expectedPublic [true, false] := by
  decide +kernel

theorem separation_control :
    ([false, true, true] : Word).filter id = ([true, false, true] : Word).filter id ∧
    project expectedPrivate expectedPublic [false, true, true] ≠
      project expectedPrivate expectedPublic [true, false, true] := by
  decide +kernel

end ChangeTrial
