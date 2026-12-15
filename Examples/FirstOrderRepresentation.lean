import Applications.Stack.Representation

namespace SquareKit.FirstOrderRepresentation
open FirstOrderCompiler FirstOrderCompiler.Representation

inductive Split : Ty → Ty → Type where
  | branch : Split .base (.prod .base .base)
  | root : Split .unit .base

def duplicate : Request Split .base (.prod .base .base) :=
  fun _ op x => op .branch x

theorem branch_law : Natural duplicate := fun _ _ _ _ _ h => h .branch

def direct : Term Split [.base] (.prod .base .base) := .prim .branch (.var .here)

theorem distinct : recover duplicate ≠ direct := by
  intro h
  cases h

theorem agree : realize (recover duplicate) = realize direct := by
  funext A op x
  exact sound op duplicate branch_law x

def tree : Request Split (.prod .unit .base) (.prod .base .base) :=
  fun _ op x => (op .root x.1,(op .branch x.2).2)

theorem tree_law : Natural tree := by
  intro A B g h f k x
  have right := congrArg Prod.snd (k .branch x.2)
  exact Prod.ext (k .root x.1) right

example (a : Type) (op : Algebra Split a) (x : a) :
    eval op (recover tree) ((),(),x) = (op .root (), (op .branch x).2) :=
  sound op tree tree_law ((),x)

end SquareKit.FirstOrderRepresentation
