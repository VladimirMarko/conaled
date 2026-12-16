import Controls
import ArithmeticCheck

set_option autoImplicit false
set_option warningAsError true
namespace RegisterCheck

theorem installed (p : Starter.Word × Starter.Word) :
    Projects.P_Client.entry_halve.execute p = List.replicate (intended p.1.length p.2.length) true :=
  Registers.Tests.installed p

theorem swapped (p : Starter.Word × Starter.Word) :
    Registers.Tests.mutant p = List.replicate (crossed p.1.length p.2.length) true := by
  simp only [crossed, nested, mix, Nat.two_mul]
  rfl

theorem exact_failure (p : Starter.Word × Starter.Word) :
    Projects.P_Client.entry_halve.execute p = Registers.Tests.mutant p ↔
    p.1.length = 0 ∨ p.1.length = 3 := by
  rw [installed, swapped, same_word]

end RegisterCheck
