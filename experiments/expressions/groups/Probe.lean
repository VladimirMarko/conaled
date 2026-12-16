import AuthorFile_Cross
import AuthorFile_Rapid

namespace Providers
open Projects

theorem cross (x y : Nat) : P_Cross.user_cross (x,y) = (y,x+1) := rfl

theorem rapid (x y : Nat) : P_Rapid.user_cross (x,y) = (y+1,2*x+1) := by
  change (y+1,x*2+1) = _
  rw [Nat.mul_comm x]

theorem totals (x y : Nat) :
    P_Cross.user_total (x,y) = x+y ∧ P_Rapid.user_total (x,y) = x+y := ⟨rfl,rfl⟩

end Providers
