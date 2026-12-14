import Examples.ScopeLibrary

/-! The selected word calculation, independent of either source representation. -/

namespace ScopeReference
open SquareKit.Author

/-- The inner local starts at y. Its two outputs append t once and twice. -/
def inner (t y : Word) : Word := (y ++ t) ++ ((y ++ t) ++ t)

def answer (x y : Word) : Word :=
  let first := inner x y
  first ++ inner first y

/-- Swap only the final two blocks. The second pass still receives the first. -/
def swapped (x y : Word) : Word :=
  let first := inner x y
  inner first y ++ first

theorem hidden : answer [false] [false] = swapped [false] [false] := rfl

theorem visible : answer [false] [true] ≠ swapped [false] [true] := by decide

theorem zeros : answer [false] [false] = List.replicate 22 false := rfl

theorem bits : answer [false] [true] =
    [true,false,true,false,false,
     true,true,false,true,false,false,
     true,true,false,true,false,false,true,false,true,false,false] := rfl

end ScopeReference
