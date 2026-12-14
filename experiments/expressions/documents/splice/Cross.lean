import AllRows
import Reference

namespace SpliceTrial
open DocumentEdit Field AuthorText EditComparison

def required : Edit :=
  .splice (.seq (.copy heading) (.add heading true)) (.seq (.copy body) (.add body false))

example : newTrial = required := rfl
example : recover user_newTrial = required := rfl
example : recover user_trial = trial := rfl

example : lower (plan newTrial) = SpliceReference.code := rfl
example : user_term user_newTrial = SpliceReference.code := rfl

example (p q : Edit) (d : Document) :
    run (.splice p q) d = SpliceReference.splice (run p) (run q) d :=
  spliceRule p q d

example (p q : user_Edit) (d : Document) :
    user_direct (user_splice p q) d =
      SpliceReference.splice (user_direct p) (user_direct q) d :=
  user_spliceRule p q d

example (d : Document) : user_direct user_newTrial d = SpliceReference.chosen d :=
  user_newResult d

example (d : Document) : run newTrial d = SpliceReference.chosen d :=
  newResult d

theorem both_runs (d : Document) {s} (z : StackMachine.Stack Word s) :
    execute (plan newTrial) d z = (SpliceReference.chosen d,z) ∧
    user_machine user_newTrial s d z = (SpliceReference.chosen d,z) :=
  ⟨end_to_end newTrial d z,agreement user_newBuilt d z⟩

example : newRun = SpliceReference.run SpliceReference.sample := rfl
example : user_newRun = SpliceReference.run SpliceReference.sample := rfl

example : newRun = (([true,false,true],[true,false,false]),[false,true,true],()) := newChecked
example : user_newRun = (([true,false,true],[true,false,false]),[false,true,true],()) :=
  user_newChecked

def outer := Edit.splice required (.seq (.copy body) (.add body false))

example : (run outer ([],[true])) = ([true],[true,false]) := rfl
example : user_direct (encode outer) ([],[true]) = ([true],[true,false]) := rfl

#eval newRun
#eval user_newRun
#eval SpliceReference.run SpliceReference.witness

end SpliceTrial
