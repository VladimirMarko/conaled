import Fit
import Rows

open Repair Joint Frontier
namespace Pair

theorem original : Certificate (get tested) (get observed) roots Slice.ends (present tested) := by
  apply initial _ accepted_table (congrArg get same_table)
  exact List.all_eq_true.mp (show roots.all (fun n => (get tested n).isSome) = true by decide +kernel)

theorem accept {k : Lean.Name} {a : Lean.ConstantInfo} {es : List Lean.Name} {u v : Index}
    (edge : edges k a = some es)
    (hits : es.all (fun n => n == k || (get tested n).isSome || Slice.ends.contains n) = true)
    (l : put k a tested = u) (r : put k a observed = v)
    (x : get u k = some a) (y : get v k = some a) :
    ∀ n, Reach (get u) roots Slice.ends n → Same (get u) (get v) n := by
  have next : ∀ m ∈ es, m ∉ Slice.ends → Repair.extend (present tested) k m := by
    intro m i f
    have h := List.all_eq_true.mp hits m i
    simp [f] at h
    exact h
  exact (realized (original.write edge next) l r x y).sound
end Pair
