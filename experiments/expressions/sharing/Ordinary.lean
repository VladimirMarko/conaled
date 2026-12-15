import OrdinaryCore
import Iteration

namespace Ordinary

open FirstOrderCompiler ScopedFamily SquareKit.Author ScopedSharing AuthorText

open Resources.FoldCompiler StackMachine.Traversal

def fork : Handler := fun _ f s b => f (b s) (b s)

theorem law_fork : user_Natural fork := by
  intro A B f g s t b c k hs hb hf
  unfold fork
  rw [hf, hb, hs]

example (s : Tail) :
    calls ((compile (StackMachine.target _ (binaryMeaning Nat Nat.add))
      (localH fork (twice xref) double)).code s) = 4 :=
  price fork law_fork _ _ _ _

example (s : Tail) :
    calls ((compile (StackMachine.target _ (binaryMeaning Nat Nat.add))
      (localH user_active xref double)).code s) = 3 :=
  price user_active user_activeLaw _ _ _ _

def older : Code 2 := join (.var .here) (.var (.there .here))

def oldSeed : Code 1 := .var .here

example : val Nat.add (localH fork (twice oldSeed) older) (((),0,0),3) = 18 :=
  value fork law_fork _ _ _ _

example (s : Tail) : steps Nat.add (localH user_active xref double) s = 19 + 2*17 := by
  have h : steps Nat.add (lifted double) s = 10 := by
    change steps Nat.add (join (n := 2) (.var .here) (.var .here)) s = 10
    rw [steps_join]
    rfl
  have hx : steps Nat.add xref s = 2 := rfl
  rw [local_steps _ user_activeLaw, h, hx]
  rfl

example (s : Tail) : steps Nat.add (localH user_active oldSeed older) s = 18 + 2*19 := by
  have h : steps Nat.add (lifted older) s = 12 := by
    change steps Nat.add (join (n := 3) (.var .here) (.var (.there (.there .here)))) s = 12
    rw [steps_join]
    rfl
  have hx : steps Nat.add oldSeed s = 1 := rfl
  rw [local_steps _ user_activeLaw, h, hx]
  rfl

example (s : Tail) : steps Nat.add (loop oldSeed older 2) s = 18 + 2*18 := by
  rw [loop_steps, older, steps_join]
  rfl

#print axioms value

#print axioms price

#print axioms local_steps

end Ordinary
