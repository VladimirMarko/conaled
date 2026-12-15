import Peel

open Starter Peel SquareKit.Author

namespace CutChecks

theorem actual_first :
    cutEntry.execute ([false,true],[true,false]) = [false,false,true,false,true] :=
  (cutEntry.correct _).2 [false] [true,false] rfl (by simp)

theorem actual_failure :
    cutEntry.execute ([false],[false,false]) = [false,false,false,false] :=
  (cutEntry.correct _).1 (by simp)

theorem reject_second :
    ¬ cutEntry.spec ([false,true],[true,false])
      (afterCut [false,true] [true,false] [false,true] [false]) := by
  intro h
  have bad := ((cutInstalled _ _ _).2.2.mpr h).symm.trans actual_first
  change [false,true,false,false,true] = [false,false,true,false,true] at bad
  contradiction

theorem arbitrary_replacement (ρ : Free → Word) (σ : Free → Term Free) (w : Word) :
    Gives ρ (replaceAll sig Free Free σ cutSelected) w ↔
      cutExpected (eval ρ (σ .x), eval ρ (σ .y)) w := by
  rw [gives_subst]
  have h : (fun v => eval ρ (σ v)) = valuation (eval ρ (σ .x), eval ρ (σ .y)) := by
    funext v
    cases v <;> rfl
  rw [h, cutSelected_meaning]

end CutChecks

#check @Peel.firstOne_sound
#check @Peel.firstOne_append
#check @Peel.cutSelected_meaning
#check @Peel.cutInstalled
#check @Peel.cutObserved
#print axioms Peel.cutEntry
#print axioms Peel.cutInstalled
#print axioms Peel.cutObserved
#print axioms CutChecks.actual_first
#print axioms CutChecks.actual_failure
#print axioms CutChecks.reject_second
#print axioms CutChecks.arbitrary_replacement
