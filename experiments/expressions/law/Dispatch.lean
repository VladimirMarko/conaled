import Recovered
import Expansion
import Applications.Stack.PrimitiveCalls

/-! A count is the number of leaves of an authored iteration tree.
The cost here counts calls in the compiled stack code. -/
namespace IterationCost
open ScopedFamily SquareKit.Author FirstOrderCompiler AuthorText StackMachine.Traversal

def repeated : Nat → Recipe
  | 0 => .pair .seed .seed
  | n+1 => .body (repeated n)

def leaves := foldTree Letter Nat Nat.add (fun _ => 1)

theorem count (t : user_Times) :
    ∀ n, user_iter t Recipe .body (repeated n) = repeated (n + leaves t) := by
  refine branching Letter (fun t => ∀ n,
    user_iter t Recipe .body (repeated n) = repeated (n + leaves t)) ?_ ?_ t
  · intro i n
    rfl
  · intro x y ih jh n
    change user_iter y Recipe .body (user_iter x Recipe .body (repeated n)) =
      repeated (n + (leaves x + leaves y))
    rw [ih, jh, Nat.add_assoc]

theorem quote_count (t : user_Times) :
    quoteHandler (user_handle t) = repeated (leaves t) := by
  have h := count t 0
  rw [Nat.zero_add] at h
  exact h

/-- The concrete count proof identifies the unique recipe even for
a source tree not known at the time this file was written. -/
theorem unique_iteration (t : user_Times) {r : Recipe}
    (law : ∀ (A : Type) f s b, r.eval (A := A) f s b = user_handle t A f s b) :
    r = repeated (leaves t) := by
  have h := (HandlerBounds.characterization (user_handle t)).mp (user_law t)
  exact (h.unique law (SuppliedLaw.derive _ (user_law t))).trans (quote_count t)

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

end IterationCost
