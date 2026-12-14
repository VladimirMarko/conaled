import Cross

namespace SpliceTrial
open DocumentEdit Field EditComparison AuthorText

/-- Count writes in both children, even when their results are discarded. -/
def writes : Edit → Nat
  | .skip => 0
  | .copy _ | .add _ _ => 1
  | .seq p q | .splice p q => writes p + writes q
  | .scoped p => writes p

example : ∃ e : user_Edit, user_Generated e ∧
    both convert (user_plan e) = ((body,[]),(heading,[])) := all_generated _

def shorter : Edit := .splice (.add heading true) (.add body false)

theorem indistinguishable (d : Document) :
    run shorter d = run newTrial d ∧ writes shorter ≠ writes newTrial :=
  ⟨rfl,by decide⟩

example : plan shorter = plan newTrial := rfl

def afterPrefix : Edit :=
  .seq (.seq (.add heading true) (.add body false)) (.splice (.copy body) (.copy heading))

example : run afterPrefix marker = ([true,false],[false,true]) := rfl

theorem afterPrefix_code {s} (z : StackMachine.Stack Word s) :
    user_machine (encode afterPrefix) s marker z = (([true,false],[false,true]),z) := by
  rw [agreement (generated _),recover_encode]
  rfl

example : user_machine user_newTrial [.base] SpliceReference.witness ([false,true,true],()) =
    (([true,false,true],[false,true,false]),[false,true,true],()) :=
  (both_runs SpliceReference.witness (s := [.base]) _).2

end SpliceTrial
