import Changed
import AuthorFile_Growth

/-! Independent change request. Both coordinate formulas are over naturals. -/
set_option autoImplicit false
set_option warningAsError true

namespace GrowthCheck
open Projects.P_Growth

def requested (n : Nat) : Nat × Nat :=
  let k := 2 ^ (n / 2)
  if n % 2 = 0 then (2 * (k - 1), 3 * (k - 1)) else (3 * k - 2, 4 * k - 3)

theorem policies (x y : Nat) :
    user_step (x, y) = ((x, y), (y + 1, 2 * x + 1)) ∧
    Growth.step (x, y) = ((x, y), (y + 1, 2 * x + 1)) := by
  change ((x,y), y + 1, x * 2 + 1) = _ ∧ _ = _
  rw [Nat.mul_comm x 2]
  exact ⟨rfl, rfl⟩

theorem formula (i : Nat) : Growth.value i = requested i := by
  unfold Growth.value Growth.scale requested
  have pos : 0 < 2 ^ (i / 2) := Nat.pow_pos (by decide)
  split
  · rw [show (i + 1) / 2 = i / 2 by omega]
    apply Prod.ext <;> simp only <;> omega
  · rw [show (i + 1) / 2 = i / 2 + 1 by omega, Nat.pow_succ]
    apply Prod.ext <;> simp only <;> omega

theorem project_formula (i : Nat) : user_value i = requested i := by
  apply Eq.trans _ (formula i)
  change (Growth.scale i + Growth.scale (i + 1),
    Growth.scale (i + 1) + Growth.scale i * 2) = _
  rw [Nat.mul_comm (Growth.scale i) 2]
  rfl

theorem installed (n : Nat) :
    entry_growth.execute n = (List.range n).map requested ∧
    Growth.entry.execute n = (List.range n).map requested := by
  constructor
  · exact (entry_growth.correct n).trans
      (congrArg (fun f => (List.range n).map f) (funext project_formula))
  · exact (Growth.entry.correct n).trans
      (congrArg (fun f => (List.range n).map f) (funext formula))
end GrowthCheck
