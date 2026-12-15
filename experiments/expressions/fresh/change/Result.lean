import Direct
import Agreement
import Cut

namespace FirstOne
open Starter

theorem alternative (x y : Word) : Alternative.cutEntry.execute (x,y) = answer x y := by
  rcases view (x ++ y) with ⟨n,eq⟩|⟨n,b,eq⟩
  · rw [absent x y n eq]
    exact Alternative.cut_failure x y (by simp [eq])
  · rw [named x y n b eq, Alternative.cut_success x y _ b (by simp) eq]
    cases b <;> simp [Alternative.afterCut, List.append_assoc]

theorem project (x y : Word) : Projects.P_Peel.entry_slice.execute (x,y) = answer x y := by
  rw [CutCheck.installed, ← CutCheck.formula_agrees]
  unfold CutCheck.formula answer
  dsimp only
  cases (x ++ y).dropWhile Bool.not with
  | nil => rfl
  | cons _ t => cases t <;> simp [List.append_assoc]

theorem all_entries (x y : Word) :
    Peel.cutEntry.execute (x,y) = answer x y ∧
    Alternative.cutEntry.execute (x,y) = answer x y ∧
    Projects.P_Peel.entry_slice.execute (x,y) = answer x y :=
  ⟨direct x y, alternative x y, project x y⟩

#print axioms all_entries
end FirstOne
