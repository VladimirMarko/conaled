import Applications.Incremental.KeySupport
import Applications.Incremental.WeightJoin

/-! Mirror the scalar join at a shared diagnostic index. A merge can
choose any key order. The comparison counter is for observation.
Its meaning depends on the merge chosen by the caller. -/
namespace Incremental.Postings.Support
open Cursor.Weight
variable {A K : Type}

structure KeyMerge (K : Type) where
  run : List K → List K → List K × Nat
  mem : ∀ x xs ys, x ∈ (run xs ys).1 ↔ x ∈ xs ∨ x ∈ ys

namespace KeyMerge
variable [LinearOrder K]

def push (x : K) (r : List K × Nat) := (x :: r.1, r.2+1)

/-- Three-way union on increasing lists. Each comparison emits one
key and exhaustion returns the unused tail. -/
def combine : List K → List K → List K × Nat
  | [], bs => (bs,0)
  | as, [] => (as,0)
  | a::as, b::bs =>
    match compare a b with
    | .lt => push a (combine as (b::bs))
    | .eq => push a (combine as bs)
    | .gt => push b (combine (a::as) bs)
termination_by xs ys => xs.length + ys.length

theorem mem_combine (x : K) (xs ys : List K) :
    x ∈ (combine xs ys).1 ↔ x ∈ xs ∨ x ∈ ys := by
  fun_induction combine xs ys <;> simp_all [push] <;> grind

def sorted : KeyMerge K := ⟨combine,mem_combine⟩

theorem comparisons (xs ys : List K) :
    (combine xs ys).2 ≤ xs.length + ys.length - 1 := by
  fun_induction combine xs ys <;> simp_all [push] <;> omega

theorem ordered (xs ys : List K) (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (combine xs ys).1.Pairwise (· < ·) := by
  fun_induction combine xs ys <;> simp_all [push,List.pairwise_cons,mem_combine,
    compare_lt_iff_lt,compare_gt_iff_gt] <;> grind
end KeyMerge

namespace Overlay

structure Cost where
  visits : Nat := 0
  calls : Nat := 0
  leaves : Nat := 0
  branches : Nat := 0
  comparisons : Nat := 0
  deriving Repr, DecidableEq

def Cost.add (a b : Cost) : Cost :=
  ⟨a.visits+b.visits,a.calls+b.calls,a.leaves+b.leaves,a.branches+b.branches,
    a.comparisons+b.comparisons⟩

structure Built (K : Type) where
  tree : Tree K
  work : Cost := {}

def Built.charge (t : Built K) (w : Cost) : Built K := {t with work := t.work.add w}

def wrap (t : Tree K) : Built K := {tree := t}

variable (u : KeyMerge K) (m : Format A K)

def node (n : Nat) (l r : Built K) : Built K :=
  let a := info l.tree
  let b := info r.tree
  let z := u.run a.keys b.keys
  ⟨.branch ⟨n,a.width+b.width,z.1⟩ l.tree r.tree,
    (l.work.add r.work).add {branches := 1,comparisons := z.2}⟩

/-- Use only on initial or inserted rows at run time. Copy the scalar
count even on raw nodes so the commuting laws require no invariant. -/
def paint : Cursor.Tree A Unit → Built K
  | .empty => wrap .empty
  | .leaf x _ _ => ⟨leaf m x,{leaves := 1}⟩
  | .node s l r => node u s.count (paint l) (paint r)

abbrev image (a : Cursor.Tree A Unit) := (paint u m a).tree

@[simp] theorem count (a : Cursor.Tree A Unit) :
    (info (image u m a)).count = a.info.count := by cases a <;> rfl

def cat (l r : Built K) := node u ((info l.tree).count + (info r.tree).count) l r

theorem image_cat (a b : Cursor.Tree A Unit) :
    image u m (a.cat b) = (cat u (wrap (image u m a)) (wrap (image u m b))).tree := by
  simp only [cat,wrap,count]
  rfl

def fork (rev : Bool) : Tree K → Option (Tree K × Tree K)
  | .branch _ l r => some (if rev then (r,l) else (l,r))
  | _ => none

def link (rev : Bool) (l r : Built K) := if rev then cat u r l else cat u l r

theorem image_fork (rev : Bool) (a : Cursor.Tree A Unit) :
    fork rev (image u m a) = (Cursor.Weight.fork rev a).map (Prod.map (image u m) (image u m)) := by
  cases rev <;> cases a <;> rfl

theorem image_link (rev : Bool) (a b : Cursor.Tree A Unit) {l r : Built K}
    (hl : l.tree = image u m a) (hr : r.tree = image u m b) :
    (link u rev l r).tree = image u m (Cursor.Weight.link rev a b) := by
  cases rev <;> simp only [link,Cursor.Weight.link,Bool.false_eq_true,ite_false,ite_true,
    image_cat,cat,node,wrap,hl,hr]

/-- Single and double rotations also charge intermediate summaries.
No cost from the previous descent is stored in either child. -/
def repair (rev : Bool) (a t : Tree K) : Built K :=
  if (info t).count ≤ 3*(info a).count then link u rev (wrap a) (wrap t)
  else match fork rev t with
  | none => link u rev (wrap a) (wrap t)
  | some (c,d) =>
    if (info c).count < 2*(info d).count then
      link u rev (link u rev (wrap a) (wrap c)) (wrap d)
    else match fork rev c with
    | none => link u rev (wrap a) (wrap t)
    | some (x,y) => link u rev (link u rev (wrap a) (wrap x)) (link u rev (wrap y) (wrap d))

theorem image_repair (rev : Bool) (a t : Cursor.Tree A Unit) :
    let z := repair u rev (image u m a) (image u m t)
    let r := Cursor.Weight.repair rev a t
    z.tree = image u m r.1 ∧ z.work.calls = 0 ∧ z.work.branches = r.2 := by
  dsimp only
  rw [repair,Cursor.Weight.repair,count,count,image_fork]
  split
  · refine ⟨image_link u m rev _ _ rfl rfl, ?_⟩
    cases rev <;> exact ⟨rfl,rfl⟩
  cases Cursor.Weight.fork rev t with
  | none => exact ⟨image_link u m rev _ _ rfl rfl, by cases rev <;> exact ⟨rfl,rfl⟩⟩
  | some z =>
    obtain ⟨c,d⟩ := z
    simp only [Option.map_some,Prod.map,count]
    split
    · refine ⟨image_link u m _ _ _ (image_link u m rev _ _ rfl rfl) rfl, ?_⟩
      cases rev <;> exact ⟨rfl,rfl⟩
    rw [image_fork]
    cases Cursor.Weight.fork rev c with
    | none => exact ⟨image_link u m rev _ _ rfl rfl, by cases rev <;> exact ⟨rfl,rfl⟩⟩
    | some z =>
      obtain ⟨x,y⟩ := z
      refine ⟨image_link u m _ _ _ (image_link u m rev _ _ rfl rfl) (image_link u m rev _ _ rfl rfl), ?_⟩
      cases rev <;> exact ⟨rfl,rfl⟩

def descend (rev : Bool) (b : Tree K) : Nat → Tree K → Built K
  | 0, a => (link u rev (wrap a) (wrap b)).charge {calls := 1}
  | n+1, a =>
    if (info a).count ≤ 3*(info b).count then (link u rev (wrap a) (wrap b)).charge {calls := 1}
    else match fork rev a with
    | none => (link u rev (wrap a) (wrap b)).charge {calls := 1}
    | some (l,r) =>
      let t := descend rev b n r
      (repair u rev l t.tree).charge {t.work with calls := t.work.calls + 1}

theorem image_descend (rev : Bool) (a b : Cursor.Tree A Unit) (fuel : Nat) :
    let z := descend u rev (image u m b) fuel (image u m a)
    let r := Cursor.Weight.descend rev b fuel a
    z.tree = image u m r.tree ∧ z.work.calls = r.calls ∧ z.work.branches = r.copies := by
  dsimp only
  induction fuel generalizing a with
  | zero => exact ⟨image_link u m rev _ _ rfl rfl, by cases rev <;> exact ⟨rfl,rfl⟩⟩
  | succ n ih =>
    rw [descend,Cursor.Weight.descend,count,count,image_fork]
    split
    · exact ⟨image_link u m rev _ _ rfl rfl, by cases rev <;> exact ⟨rfl,rfl⟩⟩
    cases Cursor.Weight.fork rev a with
    | none => exact ⟨image_link u m rev _ _ rfl rfl, by cases rev <;> exact ⟨rfl,rfl⟩⟩
    | some z =>
      obtain ⟨l,r⟩ := z
      obtain ⟨ht,hc,hb⟩ := ih r
      obtain ⟨ez,ec,eb⟩ := image_repair u m rev l (Cursor.Weight.descend rev b n r).tree
      simp only [Option.map_some,Prod.map,Built.charge,Cost.add,ht,hc,hb,ez,ec,eb]
      simp only [true_and,Nat.zero_add,Nat.add_comm]

def join (a b : Tree K) : Built K :=
  let x := (info a).count
  let y := (info b).count
  if x = 0 then ⟨b,{calls := 1}⟩
  else if y = 0 then ⟨a,{calls := 1}⟩
  else if x ≤ 3*y ∧ y ≤ 3*x then (cat u (wrap a) (wrap b)).charge {calls := 1}
  else if y < x then descend u false b x a
  else descend u true a y b

/-- Transport scalar join results independently of any key comparisons. -/
theorem image_join (a b : Cursor.Tree A Unit) :
    let z := join u (image u m a) (image u m b)
    let r := Cursor.Weight.join a b
    z.tree = image u m r.tree ∧ z.work.calls = r.calls ∧ z.work.branches = r.copies := by
  simp only [join,Cursor.Weight.join,count]
  split
  · exact ⟨rfl,rfl,rfl⟩
  split
  · exact ⟨rfl,rfl,rfl⟩
  split
  · exact ⟨(image_cat ..).symm,rfl,rfl⟩
  split <;> exact image_descend ..

end Overlay
end Incremental.Postings.Support
