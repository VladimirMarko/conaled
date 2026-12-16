import Trim
import Fit
open Lean Joint Frontier
namespace Repair

theorem smaller {s t u v : Index} {rs exits : List Name}
    {k : Name} {a b : ConstantInfo} {before after : List Name}
    (old : ∀ n, Reach (get s) rs exits n → Same (get s) (get t) n)
    (orig : get s k = some a) (prev : edges k a = some before)
    (edge : edges k b = some after)
    (subset : after.all (fun m => before.contains m || exits.contains m) = true)
    (l : put k b s = u) (r : put k b t = v)
    (x : get u k = some b) (y : get v k = some b) :
    ∀ n, Reach (get u) rs exits n → Same (get u) (get v) n := by
  apply shrink old (fun n => n = k)
  · intro n f
    rw [fit l x, fit r y]
    exact ⟨ite_eq_right f,ite_eq_right f⟩
  · rintro _ rfl
    refine ⟨⟨_,_,x,y,edge⟩,?_⟩
    rintro m ⟨c,es,h,e,i,f⟩
    rw [x] at h
    cases h
    rw [edge] at e
    cases e
    have hit := List.all_eq_true.mp subset m i
    simp [f] at hit
    exact ⟨_,_,orig,prev,hit,f⟩
end Repair
