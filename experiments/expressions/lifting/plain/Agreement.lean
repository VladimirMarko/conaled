import AuthorFile_Control
import ArithmeticCheck

set_option autoImplicit false
set_option warningAsError true
namespace RegisterCheck

theorem installed (p : Starter.Word × Starter.Word) :
    Projects.P_Regs.entry_half.execute p = List.replicate (intended p.1.length p.2.length) true :=
  (Projects.P_Regs.entry_half.correct p).symm

theorem swapped (p : Starter.Word × Starter.Word) :
    Projects.P_Control.user_switched p = List.replicate (crossed p.1.length p.2.length) true := by
  simp only [crossed, nested, mix, Nat.two_mul]
  rfl

theorem exact_failure (p : Starter.Word × Starter.Word) :
    Projects.P_Regs.entry_half.execute p = Projects.P_Control.user_switched p ↔
    p.1.length = 0 ∨ p.1.length = 3 := by
  rw [installed, swapped, same_word]

end RegisterCheck
