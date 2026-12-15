import Applications.Incremental.Matching.Batches
import Applications.Incremental.Matching.Refresh

/-! Lift a local calculation through a sum indexed by keys. -/
namespace Incremental.Matching
open VectorSum Dijkstra.Store
variable {n : Nat} {S : Type} {r : Rule S} {b : Body} {x : Input n}

structure Index (S : Type) (n : Nat) where
  rows : Store n (Counts × S)
  total : ℤ

def score (b : Body) (x : Input n) := total fun i => denote b (x i)

def Valid (b : Body) (r : Rule S) (x : Input n) (t : Index S n) :=
  (∀ i, lookup t.rows i = (x i,(r.start (x i)).1)) ∧ t.total = score b x

def init (r : Rule S) (x : Input n) : Index S n :=
  let v := Vector.ofFn fun i => let c := x i; (c,r.start c)
  ⟨v.map fun a => (a.1,a.2.1), (v.toList.map fun a => a.2.2).sum⟩

theorem init_valid (h : Sound b r) (x : Input n) : Valid b r x (init r x) := by
  constructor
  · intro i
    simp [init,lookup]
  · simp [init,Vector.toList_ofFn,List.map_ofFn,List.sum_ofFn,score,total,h.1,Function.comp_def]

def tick (r : Rule S) (t : Index S n) (a : Fin n × Counts) : Index S n :=
  let row := lookup t.rows a.1
  let z := r.step row.1 a.2 row.2
  ⟨write t.rows a.1 (row.1+a.2,z.1), t.total+z.2⟩

theorem tick_valid (h : Sound b r) {t : Index S n} (v : Valid b r x t)
    (a : Fin n × Counts) : Valid b r (increment x a) (tick r t a) := by
  obtain ⟨aux,delta⟩ := h.2 (x a.1) a.2
  constructor
  · intro i
    by_cases e : i = a.1 <;>
      simp [tick,lookup_write,v.1,increment,e,eq_comm,aux]
  · let f := fun i => denote b (x i)
    have eq : (fun j => denote b (increment x a j)) =
        assign f (a.1,denote b (x a.1 + a.2)) := by
      funext i
      by_cases e : i = a.1 <;> simp [assign,f,increment,e]
    simp only [tick,v.1,v.2,score,eq,total_assign,← delta,f,add_sub_cancel_left]

theorem apply_valid (h : Sound b r) {t : Index S n} (v : Valid b r x t) (q : Batch n) :
    Valid b r (adjust x q) (q.foldl (tick r) t) := by
  induction q generalizing t x with
  | nil => exact v
  | cons a q ih => exact ih (tick_valid h v a)

end Incremental.Matching
