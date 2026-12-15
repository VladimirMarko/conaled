import Controls
import Iteration
import LawClient

namespace ScopedSharing

open SquareKit.Author AuthorText IterationCost SuppliedLaw

def fast (prune : Bool) : BinaryCode := emit prune (leaves user_steps) chosen

theorem active : plan.action = repeated (leaves user_steps) := quote_count user_steps

theorem installed (prune : Bool) (s : Tail) (x y : Word) (z : StackOf s) :
    binaryRun Word appendWord s (fast prune) x y z = (user_direct user_example x y, z) := by
  rw [Installed.direct SuppliedLaw.installed]
  have h : plan = ⟨chosen, repeated (leaves user_steps)⟩ := congrArg (ScopedFamily.Plan.mk chosen) active
  rw [h]
  exact execute appendWord prune _ _ s x y z

/-- The reader still selects the exact old tree. The new code is linked by
execution. Its syntax can differ even when it emits the same word. -/
theorem correspondence {base live bytes tree}
    (h : ScopedFamily.checkWith ScopedFamily.selectProgram base live bytes = .ok tree)
    (picked : tree = chosen) :
    ∃ es, AuthorSource.readFile bytes = some es ∧ AuthorSource.Corresponds base live [] es ∧
      ScopedFamily.selectProgram es = .ok tree ∧ user_example = Installed.encode tree ∧
      user_lower user_example = plan.code ∧
      ∀ (prune : Bool) (s : Tail) (x y : Word) (z : StackOf s),
        binaryRun Word appendWord s (fast prune) x y z = user_run user_example s x y z := by
  obtain ⟨es, a, b, c, d, e, _⟩ := SuppliedLaw.correspondence h picked
  refine ⟨es, a, b, c, d, e, ?_⟩
  intro prune s x y z
  exact (installed prune s x y z).trans (all_terms _ _ _ _ _).symm

/-- Check the instruction and primitive tariffs against one another on
the same concrete stack, including the sentinel. -/
def measure (p : BinaryCode) (x y : Word) : IO (Nat × Nat × Word) := do
  let c := (FirstOrderCompiler.compile (StackMachine.target _ (binaryMeaning Word appendWord)) p).code singleTail
  let z := pushTail [true,false,true]
  let input := (((),x,y),z)
  let ((w,t),i) := StackMachine.runMeasured (binaryMeaning Word appendWord) c input
  let ((v,u),j) := StackMachine.Traversal.dispatch (binaryMeaning Word appendWord) c input
  unless w == v && t.1 == z.1 && u.1 == z.1 && i == c.instructions &&
      j == StackMachine.Traversal.calls c do
    throw (IO.userError "inconsistent execution or counts")
  return (j,i,w)

def report : IO Unit := do
  let k := leaves user_steps
  let x : Word := if k > 2 then [] else [false]
  let r ← measure (fast true) x [true]
  let e ← measure (fast false) x [true]
  unless r.2.2 == e.2.2 do throw (IO.userError "disagreement on output")
  IO.println s!"cost {k} {r.1} {r.2.1} {e.1} {e.2.1} {r.2.2.length}"
  if k == 1 then
    let bits (w : Word) := String.ofList (w.map (fun b => if b then '1' else '0'))
    let same ← measure (fast true) x [false]
    IO.println s!"order {bits r.2.2} {bits same.2.2}"

#eval report

#print axioms correspondence

end ScopedSharing
