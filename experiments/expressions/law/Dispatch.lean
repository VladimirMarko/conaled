import Iteration
import Applications.Stack.PrimitiveCalls

namespace IterationCost
open ScopedFamily SquareKit.Author FirstOrderCompiler AuthorText StackMachine.Traversal

def trial (b : Tree 1) (n : Nat) : Plan := ⟨.bind (.input false) b, repeated n⟩

def dispatch (p : Plan) (s : Tail) :=
  calls ((compile (StackMachine.target _ (binaryMeaning Word appendWord)) p.code).code s)

def duplicate (n : Nat) := (trial (.cat .here .here) n).code
def charge (c : BinaryCode) := Resources.FoldCompiler.bodyCost (fun _ => 1) c

theorem next_charge (n : Nat) : charge (duplicate (n+1)) =
    charge (duplicate n) + charge (duplicate n) + 1 := rfl

theorem doubling (s : Tail) (n : Nat) :
    dispatch (trial (.cat .here .here) n) s + 1 = 2 ^ (n+1) := by
  unfold dispatch
  rw [calls_compile]
  change charge (duplicate n) + 1 = _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [next_charge, pow_succ 2 (n+1), ← ih]
    omega

theorem drop (s : Tail) (n : Nat) :
    dispatch (trial (.outer (.input true)) (n+1)) s = 0 := by
  unfold dispatch
  rw [calls_compile]
  rfl

/-- Count calls from the installed lowering on any duplicate-body instance.
The starting pair contributes one call even before the first iteration. -/
theorem installed_count (s : Tail)
    (program : chosen = .bind (.input false) (.cat .here .here)) :
    calls ((compile (StackMachine.target _ (binaryMeaning Word appendWord))
      (user_lower user_example)).code s) + 1 = 2 ^ (leaves user_steps + 1) := by
  rw [Installed.lowering SuppliedLaw.installed]
  change dispatch ⟨chosen, quoteHandler (user_handle user_steps)⟩ s + 1 = _
  rw [program, quote_count]
  exact doubling _ _

example (s : Tail) : dispatch (trial (.outer (.input true)) 6) s = 0 := drop s 5

#eval (leaves user_steps, dispatch SuppliedLaw.plan singleTail)
#eval ((compile (StackMachine.target _ (binaryMeaning Word appendWord))
  SuppliedLaw.plan.code).code singleTail).instructions

end IterationCost
