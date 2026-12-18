import Init

/-! Caller compiled with just the record, with no library of clocks. -/
set_option autoImplicit false
set_option warningAsError true
namespace InstalledPull

class Engine where
  read : List Nat → List (Nat × Nat)
  checkpoint : List Nat
  instructions : Nat

def play [e : Engine] (cuts : List Nat) := e.read cuts

end InstalledPull
