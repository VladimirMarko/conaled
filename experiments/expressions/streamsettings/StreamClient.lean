import Gaps

set_option autoImplicit false
set_option warningAsError true

namespace Reading
open CounterZip

/-- An ordinary monitor can resume from its last checkpoint and report both
the delivered pairs and the left sample still waiting for a partner. -/
def monitor (startAt : Place) (slices : List Nat) :=
  let r := slices.foldl (Pulls.resume (program 2 3)) ([],startAt)
  (r.1,r.2.held)

private theorem pending : monitor start [6] = ([(0,0)],some 2) := rfl
private theorem served : monitor start [6,0,1] = ([(0,0),(2,3)],none) := rfl

end Reading
