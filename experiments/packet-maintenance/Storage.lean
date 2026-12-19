import Entry

/-! Extra checks after reveal, against every changed encoding. -/
open Trial

example (n : Nat) : (save (n,false)).fields = (true,n+2) := rfl
example (n : Nat) : (save (n,true)).fields = (false,n+5) := rfl
example (n : Nat) : restore ⟨true,n⟩ = (n-2,false) := rfl
example (n : Nat) : restore ⟨false,n⟩ = (n-5,true) := rfl
example (r : Raw) : migrate r = save r := rfl
