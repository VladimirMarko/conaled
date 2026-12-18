/-! The only row producer in the native lookup experiment. Compile this
unit separately so that even the C optimizer sees an ordinary external call. -/
set_option autoImplicit false
set_option warningAsError true

namespace FiniteProbe

abbrev Index := Fin 8
abbrev Row := Index → Nat

@[noinline] def produce (seed : Nat) (i : Index) : Nat := seed + i.val * i.val

end FiniteProbe
