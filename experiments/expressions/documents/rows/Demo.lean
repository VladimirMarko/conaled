import Controls

namespace DocumentEdit

def result (p : Plan) (d : Document) : Document :=
  (execute p d (s := []) ()).1

example : result (plan trial) marker = answer := by decide +kernel
example (d : Document) : result exchange d = (d.2,d.1) := by
  rw [result,execute_eq,swap]

#eval result (plan trial) marker
#eval withTail (plan trial) marker [true]
#eval result exchange marker

end DocumentEdit
