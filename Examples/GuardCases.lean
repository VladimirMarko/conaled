import Examples.GuardCosts
import Examples.GuardPrune
import Examples.GuardNative

namespace SquareKit.NativeBit.Semantics.Feeds.Guards
open FlagPacket FirstOrderCompiler StackMachine

namespace Trial
open Choice

def allInputs : Domain := fun _ => true
def diagonal : Domain := fun r => decide (r.1 = r.2)
def noneSeen (_ : Input) := ()
def left : Choice := .ask false (.leaf true) (.leaf false)
def right := left.rename (!·)
def redundant : Choice := .ask true (.leaf true) (.leaf true)
def conjunction : Choice := .ask false right (.leaf false)
def repeated := conjunction.rename (fun _ => false)

def substituted := conjunction.reindexed (fun _ => false)

def output (p : Choice) (r : Input) := (p.read r).keep
def trace (p : Choice) (r : Input) := (p.read r).route
example : repeated = .ask false left (.leaf false) := rfl
example : repeated.prune allInputs = left := by decide
example : conjunction.prune diagonal = left := by decide
example : conjunction.prune allInputs = conjunction := by decide
example : redundant.prune allInputs = .leaf true := by decide
example : output conjunction (true, false) ≠ output left (true, false) := by decide

example : direct allInputs (output conjunction) Prod.fst = false := by decide
example : direct allInputs (output repeated) Prod.fst = true := by decide
example : direct allInputs (trace repeated) Prod.fst = true := by decide
example : direct allInputs (output redundant) noneSeen = true := by decide
example : direct allInputs (trace redundant) noneSeen = false := by decide
example : direct diagonal (output conjunction) Prod.snd = true := by decide
example : direct diagonal (trace conjunction) Prod.fst = true := by decide
example : direct allInputs (output right) Prod.fst = false := by decide
example : direct diagonal (output right) Prod.fst = true := by decide

example : six allInputs (output conjunction) Prod.fst = ⟨false, 6, 4⟩ := by decide
example : six diagonal (output conjunction) Prod.fst = ⟨true, 6, 0⟩ := by decide
example : six allInputs (output repeated) Prod.fst = ⟨true, 6, 4⟩ := by decide
example : six allInputs (output redundant) noneSeen = ⟨true, 6, 12⟩ := by decide
example : six allInputs (trace redundant) noneSeen = ⟨false, 1, 2⟩ := by decide
example : six allInputs (output conjunction) id = ⟨true, 6, 0⟩ := by decide

example : scan allInputs (output conjunction) Prod.fst = ⟨false, 12, 12⟩ := by decide
example : scan diagonal (output conjunction) Prod.fst = ⟨true, 16, 4⟩ := by decide
example : scan allInputs (output repeated) Prod.fst = ⟨true, 16, 16⟩ := by decide
example : scan allInputs (output redundant) noneSeen = ⟨true, 16, 32⟩ := by decide
example : consult allInputs Prod.fst (conflict (output conjunction)) = ⟨false, 3, 0⟩ := by decide
example : consult diagonal Prod.fst (conflict (output conjunction)) = ⟨true, 3, 0⟩ := by decide
example : consult allInputs Prod.fst (conflict (output repeated)) = ⟨true, 4, 0⟩ := by decide
example : consult allInputs noneSeen (conflict (output redundant)) = ⟨true, 0, 0⟩ := by decide
example : scan allInputs (trace redundant) noneSeen = ⟨false, 2, 4⟩ := by decide
example : consult allInputs noneSeen (conflict (trace redundant)) = ⟨false, 1, 0⟩ := by decide
example : (repeated.code []).size = 135 := by decide
example : (left.code []).size = 87 := by decide
example : (repeated.run 3 (true, false) (tail := []) ()).2.cost = 55 := by decide
example : (left.run 3 (true, false) (tail := []) ()).2.cost = 47 := by decide

variable {tail : List Ty} (x : Nat) (z : Stack Nat tail)

theorem correlated :
    Enough diagonal (Record.keep ∘ conjunction.observed x z) Prod.fst :=
  (conjunction.exact_test Record.keep diagonal Prod.fst x z).mp (by decide)

theorem independent :
    ¬ Enough allInputs (Record.keep ∘ conjunction.observed x z) Prod.fst := by
  rw [← conjunction.exact_test]
  decide

theorem swapped (b : Bool) :
    (left.run x (b, b) z).1 = (right.run x (b, b) z).1 ∧
    (left.run x (b, b) z).2.route = (right.run x (b, b) z).2.route ∧
    (left.run x (b, b) z).2.marks ≠ (right.run x (b, b) z).2.marks := by
  obtain ⟨a, c, d⟩ := left.executed x (b, b) z
  obtain ⟨e, f, g⟩ := right.executed x (b, b) z
  rw [a, c, d, e, f, g]
  cases b <;> exact ⟨rfl, rfl, by decide⟩

theorem repeated_result (r : Input) :
    (repeated.run x r z).1 = (left.run x r z).1 := by
  have eq : repeated.prune allInputs = left := by decide
  have h := repeated.optimized allInputs x r z rfl
  rw [eq] at h
  exact h.symm

theorem lost_test :
    (repeated.run x (true, false) z).2.route ≠ (left.run x (true, false) z).2.route := by
  rw [(executed _ _ _ _).2.1, (executed left _ _ _).2.1]
  decide

theorem different :
    (left.run x (true, false) z).1 ≠ (right.run x (true, false) z).1 := by
  rw [(executed _ _ _ _).1, (executed right _ _ _).1]
  intro e
  have h := result_inj x (congrArg Prod.fst e)
  exact Bool.false_ne_true h.symm

end Trial
end SquareKit.NativeBit.Semantics.Feeds.Guards
