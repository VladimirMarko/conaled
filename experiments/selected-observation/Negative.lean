import Examples.SelectedObservation
open OracleComputation Examples.SelectedObservation

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'haltingAnswer', which is 'noncomputable' -/
#guard_msgs in
def direct : Nat := (3, haltingAnswer 0).1

noncomputable def package : Nat × Nat := (3, haltingAnswer 0)
/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'package', which is 'noncomputable' -/
#guard_msgs in
def named : Nat := package.1

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'captured', which is 'noncomputable' -/
#guard_msgs in
def hiddenClosure : Nat := (captured 0).2 ()

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'dependent', which is 'noncomputable' -/
#guard_msgs in
def hiddenIndex : Nat := (dependent 0).1
