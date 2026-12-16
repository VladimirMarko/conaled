import Applications.Resources.PrefixPeak

/-! Compare fresh scans and two previous-stop devices. Only one of
the devices maintains a tree to answer a new query. -/
namespace Resources.SignedHit
open Incremental.Ordered
variable {u : Tree}

def scanList : List ℤ → ℤ → Answer
  | [],_ => ⟨0,0,1⟩
  | x::xs,t =>
    if t ≤ 0 then ⟨0,0,1⟩ else
      let y := scanList xs (t-x)
      ⟨y.steps+1,x+y.amount,y.cost+6⟩

theorem scanList_spec (xs : List ℤ) (t : ℤ) : Fits xs t (scanList xs t) := by
  induction xs generalizing t with
  | nil => simp [Fits,scanList]
  | cons x xs ih =>
    rw [scanList]
    split
    · simp [Fits];omega
    · obtain ⟨b,e,d,k⟩ := ih (t-x)
      simp only [Fits,List.length_cons,List.take_succ_cons,List.sum_cons]
      refine ⟨by omega,by rw [e],by omega,?_⟩
      rintro (_|i) lt
      · simp;omega
      · simpa using (show x + (xs.take i).sum < t by have := k i (by omega);omega)

variable {n i : Nat}
abbrev Rows (n : Nat) := Vector ℤ n

def scan (v : Rows n) : Nat → Nat → ℤ → Answer
  | 0,_,_ => ⟨0,0,1⟩
  | k+1,i,t =>
    if t ≤ 0 then ⟨0,0,1⟩ else
      let x := v[i]?.getD 0
      let y := scan v k (i+1) (t-x)
      ⟨y.steps+1,x+y.amount,y.cost+6⟩

theorem scan_eq (v : Rows n) (k i : Nat) (t : ℤ) (hi : i+k = n) :
    scan v k i t = scanList (v.toList.drop i) t := by
  induction k generalizing i t with
  | zero => rw [List.drop_eq_nil_of_le (by simp;omega)]; rfl
  | succ k ih =>
    have lt : i < v.toList.length := by simp;omega
    rw [List.drop_eq_getElem_cons lt,scanList,scan]
    simp [ih (i+1) _ (by omega),getElem?_pos v i (show i < n by omega)]

structure Input (n : Nat) where
  rows : Rows n
  threshold : ℤ

inductive Edit (n : Nat)
  | set (j : Fin n) (x : ℤ)
  | threshold (t : ℤ)

def change (x : Input n) : Edit n → Input n
  | .set j v => {x with rows := x.rows.set j v}
  | .threshold t => {x with threshold := t}

def out (i : Nat) (a : ℤ) (z : Answer) := (i+z.steps,a+z.amount)

def fresh (i : Nat) (a : ℤ) (x : Input n) := scan x.rows (n-i) i (x.threshold-a)

def meaning (i : Nat) (a : ℤ) (x : Input n) := out i a (fresh i a x)

def tail (i : Nat) (x : Input n) := x.rows.toList.drop i

theorem fresh_spec (hi : i ≤ n) (a : ℤ) (x : Input n) :
    Fits (tail i x) (x.threshold-a) (fresh i a x) := by
  rw [fresh,scan_eq _ _ _ _ (by omega)]
  exact scanList_spec _ _

def query (u : Tree) (t : ℤ) :=
  if t ≤ 0 then (⟨0,0,1⟩ : Answer) else
    let z := seek u t
    {z with cost := z.cost+1}

theorem query_eq (hi : i ≤ n) {x : Input n} (h : Segment.Represents weight u (tail i x)) (a : ℤ) :
    out i a (query u (x.threshold-a)) = meaning i a x := by
  have fits : Fits (tail i x) (x.threshold-a) (query u (x.threshold-a)) := by
    unfold query; split
    · simp [Fits];omega
    · exact (seek_spec h (by omega)).1
  have eq := fits.unique (fresh_spec hi a x)
  simp only [Prod.mk.injEq] at eq
  simp [meaning,out,eq]

theorem scan_keep (v w : Rows n) (k i : Nat) (t : ℤ)
    (h : ∀ j, i ≤ j → j < i+(scan v k i t).steps → v[j]? = w[j]?) :
    scan w k i t = scan v k i t := by
  induction k generalizing i t with
  | zero => rfl
  | succ k ih =>
    simp only [scan] at *
    split
    · rfl
    · rename_i pos
      simp only [ite_eq_right pos] at h
      have first := h i le_rfl (by omega)
      rw [← first,ih (i+1) _ (by intro j hj hi; apply h <;> omega)]

def bypass (i stop : Nat) : Edit n → Bool
  | .threshold _ => false
  | .set j _ => decide (j.val < i ∨ stop ≤ j.val)

theorem bypass_ok (i : Nat) (a : ℤ) (x : Input n) (d : Edit n)
    (ok : bypass i (meaning i a x).1 d) :
    meaning i a (change x d) = meaning i a x := by
  cases d with
  | threshold => contradiction
  | set j v =>
    simp only [bypass,meaning,out,fresh] at ok
    have valid := of_decide_eq_true ok
    simp only [meaning,out,fresh,change]
    rw [scan_keep x.rows (x.rows.set j v) (n-i) i (x.threshold-a) (by
      intro k h l
      have ne : j.val ≠ k := by omega
      rw [Vector.getElem?_set_ne j.isLt ne])]

def replace (i : Nat) (u : Tree) : Edit n → Tree × Nat
  | .threshold _ => (u,0)
  | .set j v =>
    if j.val < i then (u,0) else
      let z := Segment.replace weight v u (j.val-i)
      (z.tree,z.joins+1)

theorem replace_ok {x : Input n} (d : Edit n) (h : Segment.Represents weight u (tail i x)) :
    let z := replace i u d
    Segment.Represents weight z.1 (tail i (change x d)) ∧ z.1.height = u.height ∧
      z.2 ≤ u.height := by
  cases d with
  | threshold => exact ⟨h,rfl,Nat.zero_le _⟩
  | set j v =>
    simp only [replace,change,tail,Vector.toList_set,List.drop_set]
    split
    · exact ⟨h,rfl,Nat.zero_le _⟩
    · exact h.replace v _

structure Device (n : Nat) where
  input : Input n
  result : Nat × ℤ
  index : Option Tree

def Ready (x : Input n) (i : Nat) : Option Tree → Prop
  | none => True
  | some t => Incremental.Ordered.Valid weight (tail i x) t

def Valid (i : Nat) (a : ℤ) (x : Input n) (s : Device n) :=
  s.input = x ∧ s.result = meaning i a x ∧ Ready x i s.index

def search (i : Nat) (a : ℤ) (x : Input n) : Option Tree → Answer
  | none => fresh i a x
  | some t => query t (x.threshold-a)

theorem search_ok (hi : i ≤ n) (a : ℤ) (x : Input n) (w : Option Tree) (h : Ready x i w) :
    out i a (search i a x w) = meaning i a x := by
  cases w with
  | none => rfl
  | some t => exact query_eq hi (x := x) (u := t) h.1 a

def init (b : Bool) (i : Nat) (a : ℤ) (x : Input n) : Device n × Nat :=
  let t := if b then some (Segment.prepare weight (tail i x)) else none
  let z := search i a x t
  (⟨x,out i a z,t⟩,z.cost)

def revise (i : Nat) (d : Edit n) : Option Tree → Option Tree × Nat
  | none => (none,0)
  | some t =>
    let z := replace i t d
    (some z.1,z.2)

def repair (i : Nat) (a : ℤ) (s : Device n) (d : Edit n) : Device n × Nat × Nat :=
  let x := change s.input d
  let (t,r) := revise i d s.index
  if bypass i s.result.1 d then (⟨x,s.result,t⟩,r,0) else
    let z := search i a x t
    (⟨x,out i a z,t⟩,r,z.cost)

theorem revise_ok (x : Input n) (d : Edit n) {w : Option Tree} (h : Ready x i w) :
    Ready (change x d) i (revise i d w).1 := by
  cases w with
  | none => trivial
  | some t =>
    obtain ⟨r,k,_⟩ := replace_ok (u := t) (x := x) (i := i) d h.1
    refine ⟨r,?_⟩
    have bound := h.2
    simp only [k,tail,List.length_drop,Vector.length_toList] at bound ⊢
    exact bound

abbrev changes (n : Nat) : Incremental.ChangeObj := ⟨Input n,Edit n,change⟩

abbrev ops (b : Bool) (n i : Nat) (a : ℤ) : Incremental.Stateful.Ops (changes n)
    (Incremental.replacement (Nat × ℤ)) where
  State := Device n
  init x := (init b i a x).1
  repair s d :=
    let z := (repair i a s d).1
    (z,z.result)
  observe s := s.result

theorem laws (hi : i ≤ n) (a : ℤ) (b : Bool) :
    Incremental.Stateful.Laws (meaning i a) (ops b n i a) (Valid i a) where
  init x := by
    have h : Ready x i (if b then some (Segment.prepare weight (tail i x)) else none) := by
      split
      · exact Segment.prepare_spec _ _
      · trivial
    exact ⟨rfl,search_ok hi a x _ h,h⟩
  repair x s d h := by
    obtain ⟨old,ans,ok⟩ := h
    have next := revise_ok x d ok
    change Valid i a (change x d) (repair i a s d).1
    simp only [repair,old,ans]
    split
    · exact ⟨rfl,(bypass_ok i a x d (by assumption)).symm,next⟩
    · exact ⟨rfl,search_ok hi a _ _ next,next⟩
  observe _ _ h := h.2.1
  boundary _ _ _ _ := rfl

theorem history (hi : i ≤ n) (a : ℤ) (b : Bool) (x : Input n) (xs : List (Edit n)) :
    let op := ops b n i a
    op.observe (op.replay (op.init x) xs) = meaning i a (xs.foldl change x) :=
  (laws hi a b).replay x _ ((laws hi a b).init x) xs

theorem query_bound (h : Segment.Represents weight u xs) (t : ℤ) :
    (query u t).cost ≤ 8*u.height + 1 := by
  simp only [query]
  split
  · dsimp only; omega
  · exact Nat.add_le_add_right (seek_spec h (by omega)).2 1

theorem path_bounds (a : ℤ) (x : Input n) (d : Edit n) (result : Nat × ℤ)
    (h : Incremental.Ordered.Valid weight (tail i x) u) :
    let z := repair i a ⟨x,result,some u⟩ d
    z.2.1 ≤ 3 * Nat.clog 2 (n-i) + 1 ∧ z.2.2 ≤ 8*(3 * Nat.clog 2 (n-i) + 1) + 1 := by
  obtain ⟨r,b⟩ := h
  obtain ⟨rep,e,le⟩ := replace_ok (x := x) d r
  have lim := query_bound rep ((change x d).threshold-a)
  simp only [tail,List.length_drop,Vector.length_toList] at b
  simp only [repair,revise,search]
  split <;> exact ⟨le.trans b,by dsimp only; omega⟩

theorem history_spec (hi : i ≤ n) (a : ℤ) (b : Bool) (x : Input n) (xs : List (Edit n)) :
    let op := ops b n i a
    let y := xs.foldl change x
    ∃ z, Fits (tail i y) (y.threshold-a) z ∧ op.observe (op.replay (op.init x) xs) = out i a z :=
  ⟨_,fresh_spec hi a _,history hi a b x xs⟩

end Resources.SignedHit
