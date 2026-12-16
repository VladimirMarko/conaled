import Starter

set_option autoImplicit false
set_option warningAsError true

namespace RegisterCheck

def mix (x y : Nat) := 2*x+y

def nested (q r y : Nat) :=
  let z := mix q y
  mix (mix (z/2) r) (mix (z%2) (mix q y))

def intended (x y : Nat) := nested (x/2) (x%2) y

def crossed (x y : Nat) := nested (x%2) (x/2) y

theorem value (x y : Nat) : intended x y = 2*x+2*(x/2)+3*y := by
  unfold intended nested mix
  dsimp
  omega

theorem misses_iff (x y : Nat) : intended x y = crossed x y ↔ x = 0 ∨ x = 3 := by
  rw [value]
  unfold crossed nested mix
  dsimp
  omega

theorem all_second_inputs (y : Nat) : intended 1 y ≠ crossed 1 y := by
  rw [Ne, misses_iff]
  decide

end RegisterCheck

namespace RegisterCheck

def quoteValue (x y : Nat) :=
  let z := mix x y
  mix (mix y (x+1)) (mix (x+2) (mix (z%2) (z/2)))

theorem quote_value (x y : Nat) :
    quoteValue x y = 5*x+4*y+6+2*(y%2)+y/2 := by
  unfold quoteValue mix
  dsimp
  omega

theorem same_word (x y : Nat) :
    List.replicate (intended x y) true = List.replicate (crossed x y) true ↔
    x = 0 ∨ x = 3 := by
  rw [← misses_iff x y]
  constructor
  · intro h
    simpa using congrArg List.length h
  · exact fun h => congrArg (fun n => List.replicate n true) h

end RegisterCheck
