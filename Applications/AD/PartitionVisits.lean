import Applications.AD.MixedPartitions
import Applications.AD.RepeatedSensitivity
import Applications.Containers.Visits

/-! Group the smooth substitution formula by the input-coordinate visits.
Each visit word can carry several groupings of the differentiation labels. -/
noncomputable section
set_option autoImplicit false
namespace Applications.AD.DualTower
open SquareKit.SmoothAlgebra Applications.Containers.Visits RepeatedSensitivity
open Classical
variable {n m k : ℕ}

def contribution (f : Operation m) (z : Fin m → Cube n) (e : Fin k → Fin n)
    (c : OrderedFinpartition k) (l : Fin c.length → Fin m) : ℝ :=
  term (iteratedFDeriv ℝ c.length f.val (fun i => read n (fun _ => false) (z i)))
    (fun j i => read n (mask (e ∘ c.emb j)) (z i)) l

theorem visits_run (f : Operation m) (z : Fin m → Cube n)
    (e : Fin k → Fin n) (he : StrictMono e) :
    read n (mask e) (run n f z) =
      ∑ w : Fin k → Fin m, ∑ p : Grouping w, contribution f z e p.1 (label w p) := by
  rw [read_run _ _ _ he, partitions, ← regroup_sum (contribution f z e)]
  apply Finset.sum_congr rfl
  intro c _
  exact words _ _

/-- The cost of retaining only maximal groups is exactly the sum of terms
whose block assignments repeat a coordinate. -/
theorem split_partitions (f : Operation m) (z : Fin m → Cube n) (e : Fin k → Fin n) :
    partitions f z e =
      (∑ c : OrderedFinpartition k, ∑ l : Fin c.length ↪ Fin m, contribution f z e c l) +
      ∑ c : OrderedFinpartition k,
        ∑ l : {l : Fin c.length → Fin m // ¬ Function.Injective l}, contribution f z e c l.1 := by
  rw [partitions, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [separated]
  congr 2
  ext; simp

end Applications.AD.DualTower
