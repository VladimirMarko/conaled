import Applications.Incremental.VectorSum
import Applications.Incremental.Future

/-! Match ordered occurrence pairs. Changes act on integer profiles.
Legality concerns the final multiplicities on both sides. -/
namespace Incremental.Matching
open VectorSum
variable {n : Nat}
abbrev Bag (n : Nat) := List (Fin n)
abbrev Counts := ℤ × ℤ
abbrev Input (n : Nat) := Fin n → Counts
abbrev Batch (n : Nat) := List (Fin n × Counts)

def pairs (l r : Bag n) := (l.flatMap fun x => r.filter (· == x)).length

def profile (l r : Bag n) : Input n := fun k => (l.count k,r.count k)

theorem count_pairs (l r : Bag n) :
    (pairs l r : ℤ) = total (fun k : Fin n => (l.count k : ℤ) * r.count k) := by
  induction l with
  | nil => simp [pairs,total]
  | cons a l ih =>
    rw [show pairs (a::l) r = r.count a + pairs l r by
      simp [pairs,List.count_eq_length_filter],Nat.cast_add,ih]
    simp only [total,List.count_cons,beq_iff_eq,Nat.cast_add,add_mul,
      Finset.sum_add_distrib, Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_eq,add_comm];simp

def expand (x : Fin n → ℤ) : Bag n :=
  (List.finRange n).flatMap fun k => List.replicate (x k).toNat k

theorem count_expand (x : Fin n → ℤ) (k : Fin n) :
    (expand x).count k = (x k).toNat := by
  rw [expand,List.count_flatMap,← List.sum_toFinset _ (List.nodup_finRange n)]
  simp only [Function.comp_apply,List.count_replicate,beq_iff_eq]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ ne; simp [ne]
  · simp

def Legal (x : Input n) := ∀ i, 0 ≤ (x i).1 ∧ 0 ≤ (x i).2

def fresh (x : Input n) := pairs (expand fun i => (x i).1) (expand fun i => (x i).2)

theorem fresh_eq {x : Input n} (h : Legal x) :
    (fresh x : ℤ) = total (fun k => (x k).1 * (x k).2) := by
  rw [fresh,count_pairs]
  congr 1
  funext i
  simp only [count_expand,Int.toNat_of_nonneg (h i).1,Int.toNat_of_nonneg (h i).2]

def increment (x : Input n) (a : Fin n × Counts) : Input n :=
  Function.update x a.1 (x a.1 + a.2)

def adjust (x : Input n) (p : Batch n) := p.foldl increment x

def net (p : Batch n) (i : Fin n) : Counts :=
  (p.map fun a => if i = a.1 then a.2 else 0).sum

theorem adjust_eq (x : Input n) (p : Batch n) (i : Fin n) :
    adjust x p i = x i + net p i := by
  induction p generalizing x with
  | nil => simp [net,adjust]
  | cons a p ih =>
    change adjust (increment x a) p i = _
    rw [ih,increment,Function.update_apply]
    by_cases e : i = a.1 <;> simp [net,e,add_assoc]

def raw (x : Input n) := total fun i => (x i).1 * (x i).2

theorem raw_increment (x : Input n) (i : Fin n) (d : Counts) :
    raw (increment x (i,d)) = raw x +
      (mulMap ℤ).change (x i) d := by
  let f := fun i => (x i).1 * (x i).2
  have h : (fun j => (increment x (i,d) j).1 * (increment x (i,d) j).2) =
      assign f (i, (x i + d).1 * (x i + d).2) := by
    funext j
    by_cases e : j = i <;> simp [assign,increment,e,f]
  unfold raw
  rw [h,total_assign]
  change total f + ((x i + d).1 * (x i + d).2 - f i) = _
  have e : f i + (mulMap ℤ).change (x i) d = (x i + d).1 * (x i + d).2 :=
    (mulMap ℤ).correct _ _
  rw [← e,add_sub_cancel_left]

def insertOne (x : Input n) (a : Fin n × Bool) :=
  increment x (a.1,if a.2 then (1,0) else (0,1))

private theorem separate {x y : Input n} (base : raw x = raw y)
    (hit : ∀ i b, raw (insertOne x (i,b)) = raw (insertOne y (i,b))) : x = y := by
  funext i
  have l := hit i true
  have r := hit i false
  simp only [insertOne,raw_increment,base] at l r
  simp [mulMap] at l r
  exact Prod.ext r l

theorem reveals {x y : Input n}
    (h : Future.answers insertOne raw x = Future.answers insertOne raw y) : x = y :=
  separate (congrFun h []) (fun i b => congrFun h [(i,b)])

theorem stable_injective {T : Type} {keep : Input n → T} (h : Future.Stable insertOne raw keep) :
    Function.Injective keep := fun _ _ e => reveals (h.least e)

theorem legal_profile (l r : Bag n) : Legal (profile l r) := by
  intro i
  simp [profile]

theorem legal_insert {x : Input n} (h : Legal x) (e : Fin n × Bool) :
    Legal (insertOne x e) := by
  intro i
  have := h i
  by_cases eq : i = e.1
  · cases he : e.2 <;> simp [insertOne,increment,eq,he] <;>
      have := h e.1 <;> omega
  · simpa [insertOne,increment,eq] using this

/-- Only legal inputs and legal continuations are needed for separation.
The empty continuation and one insertion per side and key suffice. -/
theorem counts_determined {x y : Input n} (hx : Legal x) (hy : Legal y)
    (base : fresh x = fresh y) (next : ∀ e, fresh (insertOne x e) = fresh (insertOne y e)) :
    x = y := by
  have eq (a b : Input n) (ha : Legal a) (hb : Legal b) (e : fresh a = fresh b) :
      raw a = raw b :=
    (fresh_eq ha).symm.trans ((congrArg Nat.cast e).trans (fresh_eq hb))
  exact separate (eq _ _ hx hy base) fun i b =>
    eq _ _ (legal_insert hx _) (legal_insert hy _) (next (i,b))

end Incremental.Matching
