import SquareKit.GuardedTheory.OperationRelation

/-! Operations alone do not compare predicate meanings. -/
namespace OperationTest
open SquareKit.GuardedTheory
open SquareKit.GuardedTheory.OperationRelation

def sig : Signature := ⟨Unit, fun _ => 1, Unit, fun _ => 1⟩

def small : Algebra sig where
  Carrier := Unit
  operation _ xs := xs (0 : Fin 1)
  Predicate _ _ := True

def large : Algebra sig where
  Carrier := Type
  operation _ xs := xs (0 : Fin 1)
  Predicate _ _ := False

def Chosen (_ : Unit) (A : Type) := A = Unit

theorem compatible : Closed small large Chosen :=
  fun _ _ _ h => h (0 : Fin 1)

example (t : Term sig Type) :
    t.eval large (fun _ => Unit) = Unit :=
  compatible.eval t (fun _ => ()) (fun _ => Unit) (fun _ => rfl)

def predicate : Atom sig Unit := .pred () (fun _ => .var ())

example : predicate.Eval small (fun _ => ()) ∧ ¬predicate.Eval large (fun _ => Unit) :=
  ⟨True.intro, id⟩

end OperationTest
