import Repair
open Lean Frontier AuthorSource

namespace Repair
variable {s t u v : Snapshot} {roots ends : List Name}

theorem exact_iff :
    (∃ A, Certificate s t roots ends A) ↔ ∀ n, Reach s roots ends n → Same s t n := by
  constructor
  · rintro ⟨_, h⟩
    exact h.sound
  · intro ok
    refine ⟨Reach s roots ends, fun _ h => .root h, ?_⟩
    intro n path
    obtain ⟨a,es,x,y,e⟩ := ok n path
    exact ⟨a,es,x,y,e,fun _ => .step path x e⟩

def Step (s : Snapshot) (ends : List Name) (n m : Name) : Prop :=
  ∃ a es, s n = some a ∧ edges n a = some es ∧ m ∈ es ∧ m ∉ ends

theorem shrink (old : ∀ n, Reach s roots ends n → Same s t n)
    (edit : Region)
    (keep : ∀ n, ¬edit n → u n = s n ∧ v n = t n)
    (test : ∀ n, edit n → Same u v n ∧ ∀ m, Step u ends n m → Step s ends n m) :
    ∀ n, Reach u roots ends n → Same u v n := by
  intro n path
  have past : Reach s roots ends n := by
    induction path with
    | root h => exact .root h
    | @step n a es m p x e i f ih =>
      by_cases d : edit n
      · obtain ⟨_,_,y,z,j,g⟩ := (test n d).2 m ⟨_,_,x,e,i,f⟩
        exact .step ih y z j g
      · exact .step ih ((keep n d).1.symm.trans x) e i f
  by_cases d : edit n
  · exact (test n d).1
  · unfold Same
    rw [(keep n d).1, (keep n d).2]
    exact old n past
end Repair
