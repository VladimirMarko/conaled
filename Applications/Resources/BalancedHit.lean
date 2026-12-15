import Applications.Incremental.Ordered.Edit
import Applications.Resources.FirstHitFuture
import Applications.Resources.FirstHitCost

/-! Positive residuals descend by the left sum. Ties stay on the
left to stop before zeroes. Store the full input for future edits. -/
namespace Resources.FirstHitScan.Edited.Balanced
open Incremental.Ordered Sequences.OrderedSummary Dijkstra.Store
abbrev Tree := Segment Nat (Multiplicative Nat)
def weight (i : Nat) : Multiplicative Nat := Multiplicative.ofAdd i
def total (t : Tree) := Multiplicative.toAdd t.effect

theorem sum_eq (xs : List Nat) : Multiplicative.toAdd (summary weight xs) = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,summary_append,summary_singleton]
    change x + Multiplicative.toAdd (summary weight xs) = x + xs.sum
    rw [ih]

structure Answer where
  steps : Nat
  amount : Nat
  cost : Nat
  deriving Repr

def seek : Tree → Nat → Answer
  | .empty,_ => ⟨0,0,1⟩
  | .leaf _ m,_ => ⟨1,Multiplicative.toAdd m,2⟩
  | .node _ _ l r,t =>
    let k := total l
    if t ≤ k then
      let z := seek l t
      {z with cost := z.cost+3}
    else
      let z := seek r (t-k)
      ⟨l.size+z.steps,k+z.amount,z.cost+7⟩

/-- Either exhaust the sequence or reach the target, with every earlier sum strictly short. -/
def Fits (xs : List Nat) (t : Nat) (z : Answer) :=
  z.steps ≤ xs.length ∧ z.amount = (xs.take z.steps).sum ∧
  (z.steps = xs.length ∨ t ≤ z.amount) ∧
  ∀ j < z.steps, (xs.take j).sum < t

variable {u : Tree} {xs : List Nat}

theorem seek_spec (h : Segment.Represents weight u xs) {t : Nat} (pos : 0 < t) :
    Fits xs t (seek u t) ∧ (seek u t).cost ≤ 7*u.height := by
  induction h generalizing t with
  | empty => simp [seek,Fits,Segment.height]
  | leaf a =>
    simp [seek,Fits,Segment.height,weight]
    omega
  | @join l r xs ys hl hr il ir =>
    have e : total l = xs.sum := (congrArg Multiplicative.toAdd hl.effect_eq).trans (sum_eq xs)
    simp only [Segment.join,seek,e,hl.size_eq,Segment.height]
    split
    · rename_i ok
      obtain ⟨⟨bound,eq,last,prior⟩,c⟩ := il pos
      refine ⟨⟨Nat.le_trans bound (by simp),?_,.inr ?_,?_⟩,by dsimp;omega⟩
      · rw [List.take_append_of_le_length bound];exact eq
      · rcases last with h|h
        · rw [eq,h,List.take_length];exact ok
        · exact h
      · intro j hj
        rw [List.take_append_of_le_length (hj.le.trans bound)]
        exact prior j hj
    · rename_i no
      obtain ⟨⟨bound,eq,last,prior⟩,c⟩ := ir (t := t-xs.sum) (by omega)
      simp only [Fits,List.length_append]
      refine ⟨⟨by omega,?_,by omega,?_⟩,by omega⟩
      · rw [List.take_append,List.take_of_length_le (by omega),List.sum_append]
        simp [eq]
      · intro j hj
        by_cases small : j ≤ xs.length
        · rw [List.take_append_of_le_length small]
          have h := congrArg List.sum (List.take_append_drop j xs)
          rw [List.sum_append] at h
          omega
        · rw [List.take_append,List.take_of_length_le (by omega),List.sum_append]
          have h := prior (j-xs.length) (by omega)
          omega

variable {n i a : Nat}
def tail (i : Nat) (v : Rows n) := v.toList.drop i

theorem taken (v : Rows n) (k : Nat) (h : i+k ≤ n) :
    ((tail i v).take k).sum = sumPrefix (read v) i k := by
  induction k with
  | zero => simp [sumPrefix]
  | succ k ih =>
    have lt : k < (tail i v).length := by simp [tail];omega
    rw [List.take_succ_eq_append_getElem lt,List.sum_append,ih (by omega),sum_succ]
    simp [tail,read,finiteRead,lookup,show i+k < n by omega]

def query (i a t : Nat) (u : Tree) :=
  if t ≤ a then ((i,a),1) else
    let z := seek u (t-a)
    ((i+z.steps,a+z.amount),z.cost+4)

theorem correct (hi : i ≤ n) {x : Input n}
    (h : Segment.Represents weight u (tail i x.rows)) :
    let z := query i a x.threshold u
    (∃ k, FirstHit (read x.rows) n (i,a,x.threshold) k z.1) ∧ z.2 ≤ 7*u.height+4 := by
  have len : (tail i x.rows).length = n-i := by simp [tail]
  simp only [query]
  split
  · rename_i ok
    exact ⟨⟨0,hi,by simp [sumPrefix],.inr ok,by simp⟩,by omega⟩
  · rename_i no
    obtain ⟨⟨bound,eq,last,prior⟩,c⟩ := seek_spec h (t := x.threshold-a) (by omega)
    refine ⟨⟨(seek u (x.threshold-a)).steps,by dsimp;omega,?_,?_,?_⟩,by omega⟩
    · rw [eq,taken _ _ (by omega)]
    · dsimp;omega
    · intro k lt
      have good : i+k < n := by omega
      have pre := prior k lt
      rw [taken _ _ good.le] at pre
      exact ⟨good,by dsimp;omega⟩

theorem unique {r : Nat → Nat} {s : State} {k l : Nat} {x y : Nat × Nat}
    (h : FirstHit r n s k x) (g : FirstHit r n s l y) : x = y := by
  obtain ⟨_,rfl,done,earlier⟩ := h
  obtain ⟨_,rfl,endAt,before⟩ := g
  simp only at done endAt
  rcases lt_trichotomy k l with lt|eq|gt
  · have := before k lt
    omega
  · rw [eq]
  · have := earlier l gt
    omega

theorem agree (hi : i ≤ n) {x : Input n} (a : Nat)
    (h : Segment.Represents weight u (tail i x.rows)) :
    (query i a x.threshold u).1 = meaning i a x := by
  obtain ⟨k,hk⟩ := (correct (a := a) hi h).1
  have e := (laws hi a).observe x _ (start_good hi a x)
  rw [← e]
  exact unique hk (source_correct (start_good hi a x).ran hi).1

/-- Report the number of nodes rebuilt, including the leaf. -/
def replace (i : Nat) (u : Tree) : Edit n → Tree × Nat
  | .threshold _ => (u,0)
  | .set j v =>
    if j.val < i then (u,0) else
      let z := Segment.replace weight v u (j.val-i)
      (z.tree,z.joins+1)

theorem replace_ok {x : Input n} (d : Edit n) (h : Segment.Represents weight u (tail i x.rows)) :
    let z := replace i u d
    Segment.Represents weight z.1 (tail i (applyEdit x d).rows) ∧ z.1.height = u.height ∧
      z.2 ≤ u.height := by
  cases d with
  | threshold => exact ⟨h,rfl,Nat.zero_le _⟩
  | set j v =>
    simp only [replace,applyEdit,tail,write,Vector.toList_set,List.drop_set]
    split
    · exact ⟨h,rfl,Nat.zero_le _⟩
    · exact h.replace v _

structure Index (n : Nat) where
  base : Stop n
  tree : Tree

def Ready (i a : Nat) (x : Input n) (s : Index n) :=
  Projects i a x s.base ∧ Incremental.Ordered.Valid weight (tail i x.rows) s.tree

def init (i a : Nat) (x : Input n) : Index n × Nat :=
  let b := Segment.prepare weight (tail i x.rows)
  let z := query i a x.threshold b
  (⟨⟨x,z.1⟩,b⟩,z.2)

def repair (i a : Nat) (s : Index n) (d : Edit n) :=
  let y := applyEdit s.base.input d
  let u := replace i s.tree d
  let z := if ignoreEdit i s.base.out.1 d then (s.base.out,0) else query i a y.threshold u.1
  ((⟨⟨y,z.1⟩,u.1⟩ : Index n),u.2,z.2)

theorem init_ok (hi : i ≤ n) (a : Nat) (x : Input n) : Ready i a x (init i a x).1 := by
  have h := Segment.prepare_spec weight (tail i x.rows)
  refine ⟨?_,h⟩
  simp only [init,agree hi a h.1]
  exact (stop_laws hi a).init x

theorem repair_ok (hi : i ≤ n) {x : Input n} {s : Index n} (h : Ready i a x s) (d : Edit n) :
    Ready i a (applyEdit x d) (repair i a s d).1 := by
  have same : s.base.input = x := by
    obtain ⟨y,g,e⟩ := h.1
    rw [← e];exact g.data
  obtain ⟨r,k,_⟩ := replace_ok (x := x) d h.2.1
  have hand := (stop_laws hi a).repair x s.base d h.1
  refine ⟨?_,r,?_⟩
  · change Projects i a (applyEdit x d) (lightweight i a s.base d).1 at hand
    simp only [repair,lightweight,same] at hand ⊢
    split <;> split at hand <;> first | exact hand | contradiction | rw [agree hi a r];exact hand
  · have bound := h.2.2
    simp only [repair,k,tail,List.length_drop,Vector.length_toList] at bound ⊢
    exact bound

abbrev indexed (n i a : Nat) : Incremental.Stateful.Ops (changes n)
    (Incremental.replacement (Nat × Nat)) where
  State := Index n
  init x := (init i a x).1
  observe s := s.base.out
  repair s d :=
    let z := (repair i a s d).1
    (z,z.base.out)

theorem indexed_laws (hi : i ≤ n) (a : Nat) :
    Incremental.Stateful.Laws (meaning i a) (indexed n i a) (Ready i a) where
  init := init_ok hi a
  repair _ _ d h := repair_ok hi h d
  observe x _ h := (stop_laws hi a).observe x _ h.1
  boundary _ _ _ _ := rfl

theorem indexed_history (hi : i ≤ n) (a : Nat) (x : Input n) (ps : List (Edit n)) :
    let op := indexed n i a
    op.observe (op.replay (op.init x) ps) = meaning i a (ps.foldl applyEdit x) :=
  (indexed_laws hi a).replay x _ (init_ok hi a x) ps

theorem path_bounds (hi : i ≤ n) {x : Input n} {s : Index n} (h : Ready i a x s) (d : Edit n) :
    let z := repair i a s d
    let height := 3 * Nat.clog 2 (n-i) + 1
    z.2.1 ≤ height ∧ z.2.2 ≤ 7*height + 4 := by
  have same : s.base.input = x := by
    obtain ⟨y,g,e⟩ := h.1
    rw [← e];exact g.data
  have bound := h.2.2
  simp only [tail,List.length_drop,Vector.length_toList] at bound
  obtain ⟨r,k,c⟩ := replace_ok (x := x) d h.2.1
  have q := (correct (a := a) hi r).2
  rw [k] at q
  simp only [repair,same]
  refine ⟨c.trans bound,?_⟩
  split
  · exact Nat.zero_le _
  · exact q.trans (by omega)

end Resources.FirstHitScan.Edited.Balanced
