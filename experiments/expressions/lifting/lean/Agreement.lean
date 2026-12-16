import ArithmeticCheck
import Control

set_option autoImplicit false
set_option warningAsError true
namespace RegisterCheck

theorem installed (p : Registers.Pair) : Registers.entry.execute p =
    List.replicate (intended p.1.length p.2.length) true :=
  Registers.installed p

theorem exact_failure (p : Registers.Pair) :
    Registers.entry.execute p = Registers.swapped p ↔ p.1.length = 0 ∨ p.1.length = 3 := by
  rw [installed, Registers.swapped_value]
  exact same_word _ _

end RegisterCheck
