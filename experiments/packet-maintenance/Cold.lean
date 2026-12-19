import Entry

/-! Pins the unbounded tail of the cold upgrade after reveal. -/
open Trial

example (n : Nat) (b : Bool) :
    (save (n+3,b)).fields = (n+3,!b) := by cases b <;> rfl
example (n : Nat) (b : Bool) :
    restore ⟨n+3,b⟩ = (n+3,!b) := by cases b <;> rfl
example (r : Raw) : migrate r = save r := rfl
