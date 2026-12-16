import Left
import Right
import Twice
import Noticed

theorem logical (w : Bits) :
    Left.caller w = w ∧ Right.caller w = w ∧ Twice.caller w = w ∧ Noticed.caller w = w :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem replacement (w : Bits) : clean w = w := List.append_nil w

theorem doubled (w : Bits) : backwards (backwards w) = w := List.reverse_reverse w
