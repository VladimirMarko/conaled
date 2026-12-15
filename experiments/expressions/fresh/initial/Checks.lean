import Peel

open Starter Peel SquareKit.Author

namespace Checks

theorem concrete :
    entry.display (entry.execute ([false, true], [true])) = "0111" :=
  (observed ["01","1"] [false,true] [true] rfl).2

/-- Miss just the initial inner tail. The outer tail still appears in full. -/
def omitted : Term Free :=
  let h : Extended 2 Free := .inl 0
  let t : Extended 2 Free := .inl 1
  let k : Extended 2 (Extended 2 Free) := .inl 0
  peel (.var Free.x) (cat (.var Free.y) (.var Free.y))
    (peel (.var t) (cat (.var (.inr Free.y)) (.var h))
      (cat (.var (.inr h)) (cat (.var k)
        (cat (.var (.inr (.inr Free.y))) (.var (.inr t))))))

theorem samples_insufficient :
    eval (valuation ([false,true],[true])) omitted = [false,true,true,true] ∧
    eval (valuation ([true,false],[true])) omitted = [true,false,true,false] ∧
    eval (valuation ([],[false,true])) omitted = [false,true,false,true] ∧
    ¬ entry.spec ([false,true,true],[false])
      (eval (valuation ([false,true,true],[false])) omitted) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [(installed _ _).1]
  change [false,true,false,true,true] ≠ [true,false,true,false,true,true]
  decide

theorem substitution_case (ρ : Free → Word) (x y : Term Free) :
    Gives ρ (replaceAll sig Free Free (fun | .x => x | .y => y) selected)
      (answer (eval ρ x) (eval ρ y)) := by
  rw [gives_subst]
  have h : (fun z => eval ρ (match z with | Free.x => x | Free.y => y)) =
      valuation (eval ρ x,eval ρ y) := by
    funext z
    cases z <;> rfl
  rw [h]
  exact selected_meaning _

end Checks

#check @Peel.agreement
#check @Peel.gives_subst
#check @Peel.installed
#check @Peel.observed
#print axioms Peel.agreement
#print axioms Peel.gives_subst
#print axioms Peel.entry
#print axioms Peel.installed
#print axioms Peel.observed
#print axioms Checks.concrete
#print axioms Checks.samples_insufficient
#print axioms Checks.substitution_case
