import Growth
import First

open Lean AuthorSource Joint Frontier
namespace Repair

theorem fit {t u : Index} {k : Name} {a : ConstantInfo}
    (shape : put k a t = u) (hit : get u k = some a) :
    get u = setRow (get t) k a := by
  funext n
  by_cases d : n = k
  · subst n
    exact hit.trans (ite_eq_left rfl).symm
  · rw [← shape, other k n a t d]
    exact (ite_eq_right d).symm

theorem realized {s t : Index} {k : Name} {a : ConstantInfo}
    {roots ends : List Name} {A : Region}
    (ok : Certificate (setRow (get s) k a) (setRow (get t) k a) roots ends A)
    {u v : Index} (base : put k a s = u) (live : put k a t = v)
    (l : get u k = some a) (r : get v k = some a) :
    Certificate (get u) (get v) roots ends A := by
  rw [fit base l, fit live r]
  exact ok

end Repair
