import Equivalent

open AuthorText EditComparison DocumentEdit

example : recover user_trial = trial := rfl

example : encode trial = user_trial := uniform user_built

example (d : Document) {s} (z : StackMachine.Stack Word s) :
    user_machine user_trial s d z = (run trial d,z) :=
  (compiled user_built d z).trans (end_to_end _ d z)
