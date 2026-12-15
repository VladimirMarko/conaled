import Exact
import Compare
import Invoke
import Examples.ProjectWords

namespace WordVM
open SquareKit.Author AuthorText

def observe (p : Bits → Bits) (x y w : Bits) := request program x y (p w)

theorem original (p : Bits → Bits) (x y w : Bits) :
    observe p x y w =
      some (let (out, z) := user_run user_example singleTail x y (pushTail (p w))
            (out, z.1)) := by
  unfold observe
  rw [result]
  have h : user_run user_example singleTail x y (pushTail (p w)) =
      (((x ++ y) ++ x) ++ (x ++ y), pushTail (p w)) :=
    user_checked singleTail x y (pushTail (p w))
  rw [h]
  rfl

theorem criterion (p : Bits → Bits) (x y w : Bits) :
    observe p x y w = some ((((x ++ y) ++ x) ++ (x ++ y)), w) ↔ p w = w := by
  simp only [observe, result, Option.some.injEq, Prod.mk.injEq, true_and]

theorem logical (x y w : Bits) :
    call x y w = some ((((x ++ y) ++ x) ++ (x ++ y)), w) :=
  (criterion supply x y w).mpr rfl

theorem append_empty (s : Bits) : harmless s = supply s := List.append_nil s

theorem forward (s : Bits) : via s = supply s := rfl

theorem reverse_fails : backwards [true,false] ≠ supply [true,false] := by decide

theorem drop_fails : empty [true,true] ≠ supply [true,true] := by decide

theorem parser (s : String) : parseBits s = ScopedWords.parseWord s := rfl

theorem renderer (w : Bits) : display w = ScopedWords.display w := rfl

end WordVM

namespace WordVM
open SquareKit.Author AuthorText

theorem intended (x y w : Bits) :
    call x y w = some (let (out, z) := ScopedWords.run ScopedWords.sample singleTail x y (pushTail w)
                       (out, z.1)) := by
  change observe id x y w = _
  rw [original, ScopedWords.same_tree, ScopedWords.same_machine]
  rfl

theorem replacement (x y w : Bits) : observe harmless x y w = call x y w := by
  unfold observe call
  rw [append_empty]

end WordVM
