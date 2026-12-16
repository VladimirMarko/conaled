import Selected

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks
open FirstOrderCompiler StackMachine CounterZip

def endPath := branchCode flag ++
  (branchCode (.prim .lt (.pair j (num 0))) ++
    leafCode (.pair (.pair (num 0) (.pair (num 0) (num 0))) (.pair (.pair i j) (.pair flag held))))

theorem reaches_end (p q a b x n : Nat) (h : n ≤ b) :
    used (generate p q (some n)) ⟨a,b,some x⟩ = endPath := by
  unfold used generate body
  rw [choose]
  have onFlag : test (eval denote flag ((),pack ⟨a,b,some x⟩)) = true := rfl
  rw [ite_eq_left onFlag]
  rw [choose]
  have off : test (eval denote (.prim .lt (.pair j (num n))) ((),pack ⟨a,b,some x⟩)) = false := by
    simp [test,eval,j,lookup,pack,denote,num,Nat.not_lt.mpr h]
  rw [ite_eq_right (by simp [off])]
  rfl

theorem no_pull : endPath.count "REM" = 0 ∧ endPath.count "INC" = 0 ∧
    endPath.count "LT" = 1 := by decide

end StreamBlocks
