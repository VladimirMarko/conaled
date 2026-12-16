import Applications.Parallel.PrefixBudget
import Examples.WordSwitch

/-! Compare a fallback counter with all single conversion points.
Use the executable map's balance invariant only for the cost argument. -/
namespace StackMachine.Wiring.Incremental.Chain.Joined.WaitWork
open Std.DTreeMap.Internal
open Applications.Parallel.PrefixDAG Sparse

theorem spine {t : Impl Nat (fun _ => Unit)} (h : t.Balanced) :
    t.size < 4 ^ SplitWork.path none t := by
  induction h with
  | leaf => decide
  | inner _ _ b s ih _ =>
    rw [Impl.size_inner,SplitWork.path, pow_add]
    simp only [Impl.BalancedAtRoot,Std.DTreeMap.Internal.delta] at b
    omega

theorem depth (t : Std.TreeMap Nat Unit Ord.compare) (k : Nat) (h : 4^k ≤ t.size) :
    k < SplitWork.path none t.inner.inner :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp
    (lt_of_le_of_lt h (spine t.inner.wf.balanced))

def drain : Nat → Cached.Queue → Nat × Nat
  | 0,q => (0,q.body.later.size)
  | n+1,q =>
    match Cached.pop q with
    | none => (0,q.body.later.size)
    | some (i,u) =>
      let w := drain n u
      let c := if q.low = some i then SplitWork.path none u.body.later.inner.inner else 0
      (c+w.1,w.2)

theorem erased {q : Cached.Queue} {i : Nat} {u : Cached.Queue}
    (h : Cached.pop q = some (i,u)) :
    q.body.later.size ≤ u.body.later.size + 1 ∧
    (q.low ≠ some i → q.body.later = u.body.later) := by
  rcases q with ⟨⟨xs,t⟩,l⟩
  simp only [Cached.pop,Split.popUsing] at h ⊢
  have small (j : Nat) : t.size ≤ (t.erase j).size+1 := by rw [Std.TreeMap.size_erase];split <;> omega
  split at h <;> first | contradiction | (split at h <;> grind)

theorem lower (k : Nat) (q : Cached.Queue) (n : Nat) :
    k * (q.body.later.size - max (drain n q).2 (4^k)) ≤ (drain n q).1 := by
  induction n generalizing q with
  | zero => simp [drain]
  | succ n ih =>
    rw [drain]
    split
    · simp
    next i u e =>
      specialize ih u
      obtain ⟨a,b⟩ := erased e
      simp only
      split
      · by_cases big : 4^k ≤ u.body.later.size
        · have d := depth _ _ big
          have le : q.body.later.size - max (drain n u).2 (4^k) ≤
              1 + (u.body.later.size - max (drain n u).2 (4^k)) := by omega
          have := Nat.mul_le_mul_left k le
          rw [Nat.mul_add,Nat.mul_one] at this
          omega
        · rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero];omega
      next neq => rw [b neq];omega

theorem drained {q : Cached.Queue} {xs : List Nat} (h : Cached.Matches q xs) :
    (drain xs.length q).2 = 0 := by
  induction xs generalizing q with
  | nil =>
    have e : q.body.later.isEmpty := Std.TreeMap.isEmpty_iff_forall_not_mem.mpr
      (fun i hi => List.not_mem_nil ((h.2.mem i).mp (Or.inr hi)))
    simpa [drain,Std.TreeMap.isEmpty_eq_size_eq_zero] using e
  | cons i is ih =>
    have a := Cached.popped h
    rw [List.length_cons,drain]
    cases e : Cached.pop q with
    | none => rw [e] at a; contradiction
    | some p =>
      obtain ⟨j,t⟩ := p
      rw [e] at a
      obtain ⟨ys,eq,b⟩ := a
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ih b

def arrival (q : Cached.Queue) (xs : List Nat) := xs.foldl (fun u i => Cached.add i u) q

theorem grows {q : Cached.Queue} {xs : List Nat} (h : Cached.Matches q xs)
    (m size : Nat) (above : ∀ i ∈ xs, i < m) :
    let t := arrival q (List.range' m size)
    t.body.later.size = q.body.later.size+size ∧ Cached.Matches t (xs++List.range' m size) := by
  induction size generalizing m q xs with
  | zero => simpa [arrival] using h
  | succ n ih =>
    have a := Cached.added h m
    have e : (enqueue m xs).1 = xs ++ [m] := Pending.last_only m xs above
    rw [e] at a
    have fresh : ¬ Split.Has q.body m := fun g => (lt_irrefl m) (above _ ((h.2.mem _).mp g))
    have f : q.body.front.head? ≠ some m := fun g => fresh
      (.inl (List.mem_of_mem_head? (show m ∈ q.body.front.head? from g)))
    have miss : q.body.later.contains m ≠ true := fun g => fresh (.inr g)
    have more : (Cached.add m q).body.later.size = q.body.later.size+1 := by
      simp [Cached.add,f,Std.TreeMap.size_insert,miss]
    have b := ih a (m+1) (by
      intro i hi
      rcases List.mem_append.mp hi with u|u
      · exact Nat.lt_succ_of_lt (above i u)
      · obtain rfl := List.mem_singleton.mp u;omega)
    simp only [arrival,List.range'_succ,List.foldl_cons] at b ⊢
    rw [b.1,more]
    exact ⟨by omega, by simpa using b.2⟩

/-- An increasing suffix after any conversion forces repeated descents.
Only the refresh part of the actual removal cost is needed. -/
theorem cliff {q : Cached.Queue} {xs : List Nat} (h : Cached.Matches q xs)
    (m size k : Nat) (above : ∀ i ∈ xs, i < m) :
    k * (size - 4^k) ≤ (drain (xs.length + size) (arrival q (List.range' m size))).1 := by
  obtain ⟨e,a⟩ := grows h m size above
  have b := drained a
  rw [List.length_append,List.length_range'] at b
  apply le_trans _ (lower k _ _)
  rw [b,e,Nat.zero_max]
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.le_add_left _ _) _)

theorem last_repeat (n : Nat) (xs : List Nat) (h : ∀ i ∈ xs, i < n) :
    enqueue n (xs ++ [n]) = (xs ++ [n],xs.length + 1) := by
  induction xs with
  | nil => simp [enqueue]
  | cons x xs ih =>
    have a := h x (by simp)
    specialize ih (fun i hi => h i (by simp [hi]))
    simp [enqueue,ih,not_lt.mpr a.le,a.ne']

theorem deep (n m : Nat) (xs : List Nat) (h : ∀ i ∈ xs, i < n) :
    notify (xs ++ [n]) (List.replicate m n) = (xs ++ [n],m * (xs.length+1)) := by
  induction m with
  | zero => simp [notify]
  | succ m ih =>
    rw [List.replicate_succ,notify,last_repeat n xs h,ih]
    simp [Nat.succ_mul,Nat.add_comm]

private theorem many (m n : Nat) :
    (notify (List.range n ++ [n]) (List.replicate m n)).2 = m * (n+1) := by
  rw [deep n m _ (fun _ h => List.mem_range.mp h),List.length_range]

/-- Spend the entire allowance on copies of the last rank. The conversion
occurs after the last copy, with the original front still intact. -/
private theorem exhausted (i n m : Nat) (xs : List Nat) (h : ∀ j ∈ i::xs, j < n) :
    let r : Pending.Queue := ⟨(i::xs) ++ [n],[],n⟩
    Budget.push .work ⟨.rear r,(m+1)*(xs.length+3)⟩ (List.replicate (m+1) n) =
      ⟨.tree (Adaptive.converted r),0⟩ := by
  intro r
  have pay : Budget.charged n r = (r,xs.length+3) := by
    have lt := h i List.mem_cons_self
    have p := last_repeat n (i::xs) h
    simp only [List.cons_append,List.length_cons] at p
    simp [Budget.charged,r,not_le.mpr lt,Budget.charged.extend,Pending.materialize,p]
  induction m with
  | zero => simp [Budget.push,Budget.add,pay,Budget.after]
  | succ m ih =>
    rw [Budget.push,List.replicate_succ,List.foldl_cons]
    simp only [Budget.add,pay,Nat.succ_mul (m+1),Nat.add_sub_cancel]
    rw [Budget.after,ite_eq_right (by positivity)]
    exact ih

/-- Charge materialization only when there really is a rear. -/
def flatten (r : Pending.Queue) :=
  if r.rear.isEmpty then 0 else 2 * (r.front.length + r.rear.length)

def tariff (x : Nat) (s : Budget.Queue) (next : Budget.Queue) : Nat :=
  match s.body with
  | .tree t =>
    3 + if t.body.front.head? == some x then 0
        else 2 + 4 * SplitWork.path (some x) t.body.later.inner.inner
  | .rear r =>
    let a := Budget.charged x r
    let head := 1 + (if r.front.isEmpty then 0 else 1)
    let stay := if r.front.head?.any (x ≤ ·) then 0 else 1
    let work := if a.2 = 0 then (if r.front.head? == some x then 0 else 1)
                else flatten r + 3 + 3 * (a.2 - 1)
    let change := match next.body with
      | .rear _ => 0
      | .tree _ => 3 + flatten a.1
    3 + head + stay + work + change

def removal (s u : Budget.Queue) (i : Nat) : Nat :=
  match s.body,u.body with
  | .rear r,_ => 2 + if r.front.isEmpty then 2*r.rear.length else 0
  | .tree t,.tree w =>
    let cmp := if !t.body.front.isEmpty && t.low.isSome then 1 else 0
    3 + cmp + if t.low == some i then
      4 * SplitWork.path (some i) t.body.later.inner.inner +
        SplitWork.path none w.body.later.inner.inner
    else 0
  | _,_ => 0

/-- Push each batch and remove the next key. Then exhaust the queue. -/
def play (clock : Budget.Clock) (k : Nat) (xs : List Nat) (l : List (List Nat)) :
    Except String (List Nat × Nat × Nat × Nat) := do
  let mut q := Budget.start k xs
  let mut count := 0
  let mut cut := 0
  let mut price := if k == 0 then 2 else 1+xs.length
  let mut peak := xs.length
  let mut seen := []
  for batch in l do
    for x in batch do
      count := count+1
      let u := Budget.add clock x q
      price := price + tariff x q u
      match q.body,u.body with
      | .rear _,.tree _ => cut := count
      | _,_ => pure ()
      q := u
      peak := max peak (SwitchWork.size q.body)
    let some (i,u) := Budget.pop q | do
      price := price+2
      continue
    seen := i::seen
    price := price+removal q u i
    q := u
  for _ in [:xs.length+l.flatten.length] do
    let some (i,u) := Budget.pop q | break
    seen := i::seen
    price := price+removal q u i
    q := u
  unless (Budget.pop q).isNone do throw "leftover"
  return (seen.reverse, price+2, cut, peak)

def compareCuts (xs : List Nat) (l : List (List Nat)) (thresholds : List Nat) :
    Except String (List Nat) := do
  let n := l.flatten.length
  let (expected,rear,_,_) ← play .calls (n+1) xs l
  let (got,tree,_,_) ← play .calls 0 xs l
  unless expected == got do throw "immediate"
  let mut best := rear
  let mut cut := n+1
  for i in [:n+1] do
    let (seen,price,_,_) ← play .calls i xs l
    unless expected == seen do throw "cut"
    if price < best then
      cut := i
      best := price
  let mut out := [n,rear,tree,cut,best]
  for k in thresholds do
    let (seen,price,i,peak) ← play .work k xs l
    unless expected == seen && price ≥ best do throw "budget"
    out := out ++ [i,price,peak]
  return out

def casesAt (n : Nat) := Id.run do
  let inc := List.range' 1 n
  let flip := (List.range n).map fun j => if j%2=0 then j/2+1 else n-j/2
  return [([], [inc]),([], [[1,2,2]++List.range' 3 n]),
    ([],[inc++[n+2,n+1]]),([],[flip]),([],[inc.reverse]),
    ([],[inc++List.replicate n n]),
    (inc,[List.replicate (n/2) 2 ++ List.range' (n+1) n]),
    ([],[inc,[],[],[n+3,n+1],[],[n+2]])]

open Slots Rebinding Search Frontier

def thresholds := [1,16,64,128]

def linked (d : Reverse.Index) (q : List Nat) (es : List Event) : Except String (List Nat) := do
  let rows := es.map fun e => active d (e.gate+2) e.changed
  unless rows.getLast? == some [] do throw "last activation"
  let batches := [] :: rows.dropLast
  let (seen,_,_,_) ← play .work 64 q batches
  unless seen == es.map Event.gate do throw "wrong order"
  compareCuts q batches thresholds

def onGraph {n : Nat} (net : Network n) (expected : List (Nat × Bool)) (swapped : Bool := false) :=
  SplitWork.checkGraph (Budget.start 64) Budget.pop (Budget.push .work) linked net expected swapped

private theorem checked {n : Nat} (net : Network n) (x y : Measure Weight) (k : Nat) :
    let g := graph net
    let d := Reverse.build g
    let q := (together d true true).queue
    let read := fun i => g[i]?
    let f := Reverse.users d
    let t := load (seeds x x) net
    FrontierRun.run Budget.pop (Budget.push .work) read (seeds y y) f n t (Budget.start k q) =
      Adaptive.run read (seeds y y) f n t (Adaptive.start q) := by
  have h : Sorted (together (Reverse.build (graph net)) true true).queue := by
    rw [together_eq]
    exact Reader.sorted _ _ _
  dsimp only
  rw [Budget.correct _ _ _ _ _ _ _ h,Adaptive.transfer _ _ _ _ _ h]

private theorem fresh {q : Cached.Queue} (h : Cached.Matches q []) (n k : Nat) :
    k * (n - 4^k) ≤ (drain n (arrival q (List.range' 1 n))).1 := by
  simpa using cliff h 1 n k (by simp)

def graphs (n : Nat) : Except String (List (List Nat)) := do
  let changed := (List.range (n+n)).map (·,true)
  return [
    ← onGraph (layer n n) changed,
    ← onGraph (reversedLayer n n) changed,
    ← onGraph (SwitchWork.permuted true n n) changed,
    ← onGraph (SwitchWork.permuted false n n) changed,
    ← onGraph (layer n n) ((List.range n).map (·,false)) true,
    ← onGraph SplitWork.overlap ((List.range 4).map (·,true))]

def display : Except String (List (List Nat)) := do
  let n := 64
  let k := 3
  let front := List.range' 1 n
  let slow := List.replicate k n
  let tails := [List.replicate (n-k) n,List.range' (n+1) (n-k)]
  let tests := casesAt n ++ tails.map fun suffix => (front,[slow ++ suffix])
  let base ← tests.mapM fun (xs,l) => compareCuts xs l thresholds
  return base ++ (← graphs n)

end StackMachine.Wiring.Incremental.Chain.Joined.WaitWork
