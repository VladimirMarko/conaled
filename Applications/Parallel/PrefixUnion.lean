import Applications.Parallel.PrefixRank

/-! Merge two sorted queues and connect a descending bucket to the
existing scheduler by equality with repeated insertion. -/
namespace Applications.Parallel.PrefixDAG.Sparse
open Search
namespace Frontier

private def push (x : Nat) (r : List Nat × Nat) := (x :: r.1,r.2+1)

/-- Return the union and number of head comparisons. Equal ranks advance both lists. -/
def union : List Nat → List Nat → List Nat × Nat
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | x::xs, y::ys =>
    match compare x y with
    | .lt => push x (union xs (y::ys))
    | .eq => push x (union xs ys)
    | .gt => push y (union (x::xs) ys)
termination_by xs ys => xs.length + ys.length

theorem work (xs ys : List Nat) :
    (union xs ys).2 ≤ xs.length + ys.length - 1 ∧
    (union xs ys).2 ≤ (union xs ys).1.length := by
  fun_induction union xs ys <;> simp only [push,List.length_cons,List.length_nil] at * <;> omega

theorem member (xs ys : List Nat) (k : Nat) :
    k ∈ (union xs ys).1 ↔ k ∈ xs ∨ k ∈ ys := by
  fun_induction union xs ys <;> simp_all only [push,List.mem_cons,List.not_mem_nil,compare_eq_iff_eq] <;> grind

theorem ordered {xs ys : List Nat} (a : Sorted xs) (b : Sorted ys) :
    Sorted (union xs ys).1 := by
  fun_induction union xs ys
  all_goals simp only [push,Sorted,List.pairwise_cons,member,compare_lt_iff_lt,
    compare_eq_iff_eq,compare_gt_iff_gt,List.mem_cons] at *
  all_goals grind

theorem exact_queue {xs ys : List Nat} (a : Sorted xs) (b : Sorted ys) :
    (union xs ys).1 = (notify xs ys).1 := by
  apply List.Pairwise.eq_of_mem_iff (ordered a b) (a.notify ys)
  intro k
  rw [member,mem_notify,or_comm]

structure Charge where
  queue : List Nat
  tests : Nat
  reversed : Nat
  copied : Nat
  deriving Repr

def mergeReversed (q xs : List Nat) : Charge :=
  let v := union q xs.reverse
  ⟨v.1,v.2,xs.length,v.2⟩

/-- The incoming ranks descend. The queue increases. -/
def offer (q xs : List Nat) : Charge :=
  match q, xs with
  | _, [] => ⟨q,0,0,0⟩
  | [], _ => ⟨xs.reverse,0,xs.length,0⟩
  | _::_, [_] =>
    let v := union q xs
    ⟨v.1,v.2,0,v.2⟩
  | j::_, x::_::_ =>
    if x < j then ⟨List.reverseAux xs q,1,xs.length,0⟩
    else
      let z := mergeReversed q xs
      {z with tests := z.tests + 1}

theorem mergeReversed_spec {q xs : List Nat} (a : Sorted q) (b : xs.Pairwise (· > ·)) :
    (mergeReversed q xs).queue = (notify q xs).1 := by
  have h : Sorted xs.reverse := List.pairwise_reverse.mpr b
  exact (exact_queue a h).trans (notify_eq a fun i => List.mem_reverse)

theorem offer_spec {q xs : List Nat} (a : Sorted q) (b : xs.Pairwise (· > ·)) :
    (offer q xs).queue = (notify q xs).1 := by
  have h : Sorted xs.reverse := List.pairwise_reverse.mpr b
  match q,xs with
  | _, [] => simp [offer,notify]
  | [], x::xs =>
    simpa only [offer,mergeReversed,union] using mergeReversed_spec a b
  | j::js, [x] =>
    exact exact_queue a (by simp [Sorted])
  | j::js, x::y::ys =>
    rw [offer]
    split
    · rename_i lt
      simp only [List.reverseAux_eq]
      apply List.Pairwise.eq_of_mem_iff _ (a.notify _)
      · simp only [List.mem_append,List.mem_reverse,mem_notify,implies_true]
      apply List.pairwise_append.mpr
      refine ⟨h,a,?_⟩
      intro c hc d hd
      rw [List.mem_reverse,List.mem_cons] at hc
      have low : c ≤ x := hc.elim (fun e => e.le) (fun e => ((List.pairwise_cons.mp b).1 c e).le)
      have high : j ≤ d := (List.mem_cons.mp hd).elim (fun e => e.ge)
        (fun e => ((List.pairwise_cons.mp a).1 d e).le)
      exact lt_of_le_of_lt low (lt_of_lt_of_le lt high)
    · exact mergeReversed_spec a b

theorem offer_bound (q xs : List Nat) :
    let z := offer q xs
    z.tests ≤ q.length + xs.length ∧ z.copied ≤ z.tests ∧ z.reversed ≤ xs.length := by
  have r := (work q xs.reverse).1
  have t := (work q xs).1
  rw [List.length_reverse] at r
  simp only [offer,mergeReversed]
  split
  all_goals try split
  all_goals simp only [List.length_cons,List.length_nil] at *
  all_goals omega

theorem descending (d : Reverse.Index) (k : Nat) :
    (Reverse.users d k).Pairwise (· > ·) :=
  (PositiveTrie.get d k).ordered_keys.imp (by intro i j h; exact compare_lt_iff_lt.mp h)

def active (d : Reverse.Index) (k : Nat) (b : Bool) :=
  if b then Reverse.users d k else []

theorem active_descending (d : Reverse.Index) (k : Nat) (b : Bool) :
    (active d k b).Pairwise (· > ·) := by
  cases b
  · exact List.Pairwise.nil
  · exact descending d k

def together (d : Reverse.Index) (x y : Bool) : Charge :=
  let l := active d 0 x
  let r := active d 1 y
  let u := offer l.reverse r
  {u with reversed := u.reversed + l.length}

theorem together_eq (d : Reverse.Index) (x y : Bool) :
    (together d x y).queue = (Reader.start (Reverse.users d) x y).1 := by
  have s : Sorted (active d 0 x).reverse := List.pairwise_reverse.mpr (active_descending d 0 x)
  simp only [together,offer_spec s (active_descending d 1 y)]
  apply List.Pairwise.eq_of_mem_iff (s.notify _) (Reader.sorted ..)
  intro k
  simp only [Reader.start,mem_notify,List.mem_reverse,List.mem_append,active,List.not_mem_nil,or_false]
  exact or_comm

theorem together_bound (d : Reverse.Index) (x y : Bool) :
    let z := together d x y
    let n := (active d 0 x).length + (active d 1 y).length
    z.tests ≤ n ∧ z.reversed + z.copied ≤ 2*n := by
  have h := offer_bound (active d 0 x).reverse (active d 1 y)
  simp only [List.length_reverse] at h
  simp only [together]
  omega
end Frontier
end Applications.Parallel.PrefixDAG.Sparse
