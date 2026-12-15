import Change
import Peel

namespace FirstOne
open Starter

theorem direct (x y : Word) : Peel.cutEntry.execute (x,y) = answer x y := by
  have ok : Peel.cutExpected (x,y) (Peel.cutEntry.execute (x,y)) := Peel.cutEntry.correct (x,y)
  rcases view (x ++ y) with ⟨n,eq⟩|⟨n,b,eq⟩
  · rw [absent x y n eq]
    exact ok.1 (show true ∉ x ++ y by simp [eq])
  · rw [named x y n b eq, ok.2 _ b eq (by simp)]
    cases b <;> rfl

#print axioms direct
end FirstOne
