import Growth
import InstalledShare

namespace ScopedSharing.Fast
open SquareKit.Author AuthorText IterationCost

theorem shape : chosen = nested := rfl

theorem installed_fast (s : Tail) (x y : Word) (z : StackOf s) :
    binaryRun Word appendWord s (emitFast (leaves user_steps)) x y z =
      user_run user_example s x y z := by
  rw [SuppliedLaw.execution]
  have h : SuppliedLaw.plan = ⟨nested, repeated (leaves user_steps)⟩ :=
    congrArg₂ ScopedFamily.Plan.mk shape active
  rw [h]
  exact run appendWord List.append_assoc _ s x y z

open FirstOrderCompiler StackMachine

/-- Compare with any compiled competitor that matches the author's run
on two distinct singletons, keeping the chosen saved tail. -/
theorem installed_bound (c : BinaryCode) (s : Tail) (z : StackOf s)
    (ok : binaryRun Word appendWord s c [false] [true] z =
      user_run user_example s [false] [true] z) :
    let op := @binaryMeaning Word appendWord
    Traversal.calls ((compile (target _ (@op)) (emitFast (leaves user_steps))).code s) ≤
      3 * Traversal.calls ((compile (target _ (@op)) c).code s) := by
  dsimp only
  rw [Traversal.calls_compile, Traversal.calls_compile]
  have e := ok.trans ((SuppliedLaw.all_terms _ _ _ _ _).trans
    (installed false s [false] [true] z).symm)
  rw [executes,executes] at e
  have same : binaryValue Word appendWord c [false] [true] =
      binaryValue Word appendWord (emit false (leaves user_steps) nested) [false] [true] :=
    (Prod.mk.inj e).1
  cases h : leaves user_steps with
  | zero =>
    rw [h] at same
    have lo := lower c 0 0 (by decide) same
    rw [zero, attained]
    omega
  | succ m =>
    rw [h] at same
    exact competitive m c same


def compare : IO Unit := do
  let k := leaves user_steps
  let r ← measure (emitFast k) [false] [true]
  let e ← measure (fast false) [false] [true]
  unless r.2.2 == e.2.2 && r.2.2.length == size k k do
    throw (IO.userError "output mismatch")
  IO.println s!"binary {k} {r.1} {r.2.1} {e.1} {e.2.1} {r.2.2.length}"

#eval compare
#print axioms installed_fast
#print axioms installed_bound
#print axioms separates
end ScopedSharing.Fast
