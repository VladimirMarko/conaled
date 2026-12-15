import Evidence

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler
variable {S : Type} {n : S → Nat}

/-- Execute the recovered action on the declared word provider. -/
def run (h : Handler n) (d : Ops n Word) (t : user_Term) (x y : Word)
    (s : Tail) (z : StackOf s) :=
  StackMachine.run (supply appendWord d)
    ((compile (StackMachine.target _ (supply appendWord d)) (emit h t)).code s)
    (((),x,y),z)

theorem cleared (t : user_Term) (x y : Word) (s : Tail) (z : StackOf s) :
    run (n := user_zero) user_active user_blankOps t x y s z = (user_direct t x y,z) := by
  unfold run
  refine (correct (n := user_zero) user_active constant appendWord user_blankOps x y t s z).trans ?_
  rfl

theorem tagged (t : user_Term) (x y : Word) (s : Tail) (z : StackOf s) :
    run (n := user_profile) user_taggedHandler user_taggedOps t x y s z =
      (user_taggedDirect t x y,z) := by
  unfold run
  refine (correct (n := user_profile) user_taggedHandler unary appendWord user_taggedOps x y t s z).trans ?_
  rfl

theorem order (x y : Word) (s : Tail) (z : StackOf s) :
    run (n := user_profile) user_taggedHandler user_taggedOps user_capture x y s z =
      (appendWord (snoc y blue) (snoc x blue),z) := by
  rw [tagged, user_order]

example : user_taggedDirect user_capture [false] [] ≠
    user_taggedDirect user_capture [] [false] := by
  rw [user_order, user_order]
  decide

open FirstOrderCompiler.Representation

theorem constant_recipe :
    recover (request (n := user_zero) user_active) =
      .prim .body (.prim (.call (firstSlot nilIndex)) .unit) := rfl

theorem unary_recipe :
    recover (request (n := user_profile) user_taggedHandler) =
      .prim .body (.prim (.call blue) (.pair (.var .here) .unit)) := rfl

end Capability
