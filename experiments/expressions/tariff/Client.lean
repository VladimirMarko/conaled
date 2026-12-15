import Demand
import LawClient

namespace Fork
open FirstOrderCompiler SquareKit.Author ScopedSharing StackMachine AuthorText

def outerSeed : Code 0 := Ordinary.join ScopedSharing.xref (secondArg binarySig)
def innerSeed : Code 1 := Ordinary.join (.var .here) (Term.rename (fun v => .there v) ScopedSharing.xref)
def inner : Flat 1 := .join .arg (.older .here)

def client (w : Nat) (s : Tail) : Program Ops (context (ctx 0)) s .base s :=
  (retain outerSeed s).append ((selectFork w (fun _ => innerSeed) inner s).append (finish s))

theorem client_value {A : Type} (f : A → A → A) (w : Nat)
    (s : Tail) (x y : A) (z : Stack A s) :
    run (binaryMeaning A f) (client w s) (((),x,y),z) =
      (SuppliedLaw.plan.value f x y,z) := by
  unfold client
  erw [run_append, run_retain, run_append, selected, Ordinary.value _ user_activeLaw]
  rfl

theorem agreement (w : Nat) (s : Tail) (x y : Word) (z : StackOf s) :
    run (binaryMeaning Word appendWord) (client w s) (((),x,y),z) =
      user_run user_example s x y z := by
  rw [client_value, SuppliedLaw.execution]
  rfl

#eval run (binaryMeaning Word appendWord) (client 0 [.base]) (((),[false],[true]),[true],())
#eval ((client 0 []).instructions, Traversal.calls (client 0 []))

end Fork
