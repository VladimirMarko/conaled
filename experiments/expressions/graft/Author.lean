import Position
import Translate

namespace SquareKit.ContextualPacket
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport DependentPairTypedClient LanguagePacket
open IndependentPacket Judgment

/-- A call label and its index assignment. The payload slot is lifted implicitly. -/
structure Use where
  label : String
  argument : Input

structure Plan where
  name : String
  base : Input
  first : Use
  second : Use

inductive Side where
  | first
  | second

def Plan.atSide (p : Plan) : Side → Use
  | .first => p.first
  | .second => p.second

def Plan.openCall (p : Plan) (s : Side) := call p.base (p.atSide s).argument

def Plan.index (p : Plan) (s : Side) := plug p.base (p.atSide s).argument

abbrev Goal (e : Input) := Proof (term (inputs e) (source e) (fiber e))

structure Answer where
  plan : Plan
  selected : Side
  result : ∀ s, Goal (plan.index s)

/-- Supply one derivation in its declaration context. -/
def share (p : Plan) (s : Side) (d : Goal p.base) : Answer :=
  ⟨p, s, fun i => completed d (p.atSide i).argument⟩

/-- An ordinary client can use native directly with the expanded arguments. -/
def explicit (p : Plan) (s : Side)
    (a : Goal (p.index .first)) (b : Goal (p.index .second)) : Answer :=
  ⟨p, s, fun i => match i with | .first => a | .second => b⟩

namespace Answer

variable (a : Answer) (i : Side)

abbrev output := a.plan.index i

noncomputable def translated :
    Derivation eliminationPresentation (fun _ => Empty)
      (term ((inputs (a.output i)).map projectionToElimination) (target (indexCode (a.output i)))
        (projectionToElimination.act (fiber (a.output i)))) := by
  rw [← exact_quote]
  exact DependentPairJudgments.compile (a.result i)

open FirstOrderCompiler in
theorem runs (n v : Nat) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote (machine (a.output i) tail) ((((), n), v), z) =
      ((key a.plan.base (key (a.plan.atSide i).argument n), v), z) := by
  rw [IndependentPacket.execute]
  exact congrArg (fun k => ((k, v), z))
    (IncrementalCompositional.replace_meaning (fun _ => (a.plan.atSide i).argument)
      a.plan.base (fun _ => n))

theorem recover_value (n : Nat) (v : Fin (key (a.output i) n + 2)) :
    readBack (a.output i) n v.val = some (direct (a.output i) n v) :=
  IndependentPacket.replay _ _ _

end Answer

end SquareKit.ContextualPacket
