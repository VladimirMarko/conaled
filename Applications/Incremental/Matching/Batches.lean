import Applications.Incremental.Matching.Bags
import Applications.Dijkstra.Store

/-! A reusable scratch vector. Accumulate all signed records first.
Revisit the raw keys, clear their slots and emit each nonzero change once. -/
namespace Incremental.Matching
open Dijkstra.Store
variable {n : Nat}

abbrev Slots (n : Nat) := Store n Counts

def blank (n : Nat) : Slots n := Vector.replicate n 0

def Clear (v : Slots n) := ∀ i, lookup v i = 0

theorem clear_blank (n : Nat) : Clear (blank n) := by
  intro i
  simp [lookup,blank]

theorem accum_eq (v : Slots n) (p : Batch n) :
    lookup (accum (· + ·) v p) = adjust (lookup v) p := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    rw [show accum (· + ·) v (a::p) = accum (· + ·) (accumStep (· + ·) v a) p from rfl,ih]
    change adjust _ p = adjust (increment (lookup v) a) p
    congr 1
    funext i
    simp [increment,accumStep,lookup_write,Function.update_apply,eq_comm]

def drain (v : Slots n) : Batch n → Slots n × Batch n
  | [] => (v,[])
  | a::p =>
    let d := lookup v a.1
    let t := drain (write v a.1 0) p
    if d = 0 then t else (t.1,(a.1,d)::t.2)

theorem drain_clear (v : Slots n) (p : Batch n) (i : Fin n) :
    lookup (drain v p).1 i = if i ∈ p.map Prod.fst then 0 else lookup v i := by
  induction p generalizing v with
  | nil => simp [drain]
  | cons a p ih =>
    rw [drain]
    split <;> simp only [ih,lookup_write,List.map_cons,List.mem_cons] <;> grind

theorem net_drain (v : Slots n) (p : Batch n) (i : Fin n) :
    net (drain v p).2 i = if i ∈ p.map Prod.fst then lookup v i else 0 := by
  induction p generalizing v with
  | nil => simp [drain,net]
  | cons a p ih =>
    have cons (b : Fin n × Counts) (q : Batch n) :
        net (b::q) i = (if i = b.1 then b.2 else 0) + net q i := rfl
    rw [drain]
    split <;> simp only [cons,ih,lookup_write,List.map_cons,List.mem_cons] <;> grind

theorem mem_drain (v : Slots n) (p : Batch n) (i : Fin n) :
    i ∈ (drain v p).2.map Prod.fst ↔ i ∈ p.map Prod.fst ∧ lookup v i ≠ 0 := by
  induction p generalizing v with
  | nil => simp [drain]
  | cons a p ih =>
    rw [drain]
    split <;> simp only [List.map_cons,List.mem_cons,ih,lookup_write] <;> grind

theorem nodup_drain (v : Slots n) (p : Batch n) : ((drain v p).2.map Prod.fst).Nodup := by
  induction p generalizing v with
  | nil => exact .nil
  | cons a p ih =>
    rw [drain]
    split
    · exact ih _
    · rw [List.map_cons,List.nodup_cons]
      exact ⟨by simp [mem_drain,lookup_write],ih _⟩

def group (v : Slots n) (p : Batch n) := drain (accum (· + ·) v p) p

theorem net_of_absent (p : Batch n) (i : Fin n) (h : i ∉ p.map Prod.fst) : net p i = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    change (if i = a.1 then a.2 else 0) + net p i = _
    simp [h.1,ih h.2]

theorem group_spec {v : Slots n} (h : Clear v) (p : Batch n) :
    let (w,q) := group v p
    Clear w ∧ (q.map Prod.fst).Nodup ∧
      (∀ i, i ∈ q.map Prod.fst ↔ net p i ≠ 0) ∧ ∀ x, adjust x q = adjust x p := by
  dsimp only [group]
  refine ⟨?_,nodup_drain ..,?_,?_⟩
  · intro i
    rw [drain_clear,accum_eq,adjust_eq,h,zero_add]
    split
    · rfl
    · exact net_of_absent _ _ (by assumption)
  · intro i
    rw [mem_drain,accum_eq,adjust_eq,h,zero_add]
    exact ⟨And.right,fun e => ⟨by_contra fun a => e (net_of_absent p i a),e⟩⟩
  · intro x
    funext i
    rw [adjust_eq,adjust_eq,net_drain,accum_eq,adjust_eq,h,zero_add]
    split
    · rfl
    · rw [net_of_absent p i (by assumption)]

def check (x : Input n) (q : Batch n) : Bool :=
  q.all fun a => let c := x a.1 + a.2; decide (0 ≤ c.1 ∧ 0 ≤ c.2)

theorem net_of_mem {q : Batch n} (d : (q.map Prod.fst).Nodup)
    {a : Fin n × Counts} (h : a ∈ q) : net q a.1 = a.2 := by
  induction q with
  | nil => contradiction
  | cons b q ih =>
    rw [List.map_cons,List.nodup_cons] at d
    change (if a.1 = b.1 then b.2 else 0) + net q a.1 = _
    rcases List.mem_cons.mp h with rfl | ha
    · simp [net_of_absent _ _ d.1]
    · have e : a.1 ≠ b.1 := fun eq => d.1 (eq ▸ List.mem_map_of_mem ha)
      simp [e,ih d.2 ha]

theorem check_iff {x : Input n} {q : Batch n} (h : Legal x) (d : (q.map Prod.fst).Nodup) :
    check x q = true ↔ Legal (adjust x q) := by
  simp only [check,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro ok i
    rw [adjust_eq]
    by_cases hit : i ∈ q.map Prod.fst
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
      rw [net_of_mem d ha]
      exact ok a ha
    · rw [net_of_absent q i hit,add_zero]
      exact h i
  · intro ok a ha
    have e := ok a.1
    rwa [adjust_eq, net_of_mem d ha] at e

def occurrences (l r : Bag n) : Batch n :=
  (l.map (fun i => (i,(1,0)))) ++ (r.map fun i => (i,(0,1)))

def countBags (l r : Bag n) := accum (· + ·) (blank n) (occurrences l r)

theorem countBags_eq (l r : Bag n) : lookup (countBags l r) = profile l r := by
  funext i
  rw [countBags,accum_eq,adjust_eq,clear_blank _ i, zero_add]
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons a r ih =>
      change (if i = a then ((0,1) : Counts) else 0) + net (occurrences [] r) i = _
      rw [ih]
      by_cases h : i = a <;> simp [profile,h,Ne.symm,add_comm]
  | cons a l ih =>
    change (if i = a then ((1,0) : Counts) else 0) + net (occurrences l r) i = _
    rw [ih]
    by_cases h : i = a <;> simp [profile,h,Ne.symm,add_comm]

end Incremental.Matching
