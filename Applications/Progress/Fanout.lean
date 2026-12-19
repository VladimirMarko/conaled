import Applications.Progress.Feedback
import Applications.Progress.SequenceTotal

/-! Two independent pull schedules for one pure coalgebra. Each output
occurrence is produced once. Until its second read it is stored in the
other reader's queue. Counts refer to source transitions and live entries. -/
namespace Progress.Fanout
open Feedback

inductive Reader where
  | left
  | right
  deriving DecidableEq, Repr

open Reader
variable {S A : Type}

/-- Only one queue can be nonempty from an empty start. -/
structure Shared (S A : Type) where
  cursor : S
  pulls : Nat
  lhs : List A
  rhs : List A
  deriving Repr

def empty (s : S) : Shared S A := ⟨s,0,[],[]⟩

def flip (x : Shared S A) : Shared S A := ⟨x.cursor,x.pulls,x.rhs,x.lhs⟩

def pull (c : Coalgebra S A) (x : Shared S A) : A × Shared S A :=
  match x.lhs with
  | a::xs => (a,{x with lhs := xs})
  | [] =>
    let y := c x.cursor
    (y.1,⟨y.2,x.pulls+1,[],x.rhs ++ [y.1]⟩)

def share (c : Coalgebra S A) : Mealy (Shared S A) Reader (Reader × A)
  | x, .left => let y := pull c x; ((left,y.1),y.2)
  | x, .right => let y := pull c (flip x); ((right,y.1),flip y.2)

/-- Independent cursors recompute once on every request. -/
def copies (c : Coalgebra S A) : Mealy (S × S) Reader (Reader × A)
  | (s,t), .left => let y := c s; ((left,y.1),(y.2,t))
  | (s,t), .right => let y := c t; ((right,y.1),(s,y.2))

def retained (x : Shared S A) := x.lhs.length + x.rhs.length

def lag (i j : Nat) := i - j + (j - i)

/-- Specification only. Reconstruct the frontier and both unpaid suffixes. -/
def frontier (c : Coalgebra S A) (s : S) (i j : Nat) : Shared S A :=
  ⟨advance c s (max i j), max i j,
    unfold c (advance c s i) (j-i), unfold c (advance c s j) (i-j)⟩

theorem space (c : Coalgebra S A) (s : S) (i j : Nat) :
    retained (frontier c s i j) = lag i j := by
  simp [retained, frontier, lag, Nat.add_comm]

theorem swap (c : Coalgebra S A) (s : S) (i j : Nat) :
    flip (frontier c s i j) = frontier c s j i := by
  simp [flip, frontier, max_comm]

private theorem advance_one (c : Coalgebra S A) (s : S) (i : Nat) :
    advance c s (i+1) = (c (advance c s i)).2 := by
  rw [advance_add]
  rfl

theorem pull_frontier (c : Coalgebra S A) (s : S) (i j : Nat) :
    pull c (frontier c s i j) = ((c (advance c s i)).1,frontier c s (i+1) j) := by
  by_cases lt : i < j
  · have gap : j-i = (j-(i+1))+1 := by omega
    simp only [frontier, max_eq_right lt.le, max_eq_right (show i+1 ≤ j from lt), gap, Nat.sub_eq_zero_of_le lt.le,
      Nat.sub_eq_zero_of_le lt, advance_one, pull, unfold]
  · have due : unfold c (advance c s j) (i+1-j) =
        unfold c (advance c s j) (i-j) ++ [(c (advance c s i)).1] := by
      rw [show i+1-j = (i-j)+1 by omega, unfold_add, ← advance_add,
        show j+(i-j) = i by omega]
      rfl
    simp only [frontier, max_eq_left (show j ≤ i by omega),
      max_eq_left (show j ≤ i+1 by omega), Nat.sub_eq_zero_of_le (show j ≤ i by omega),
      Nat.sub_eq_zero_of_le (show j ≤ i+1 by omega), due, advance_one, pull, unfold]

def bump (r : Reader) (i : Nat) (d : Reader) := if d = r then i+1 else i

theorem step (c : Coalgebra S A) (s : S) (i j : Nat) (d : Reader) :
    share c (frontier c s i j) d =
      ((copies c (advance c s i,advance c s j) d).1,
        frontier c s (bump left i d) (bump right j d)) := by
  cases d <;> simp [share, copies, swap, pull_frontier, bump]

theorem replay (c : Coalgebra S A) (s : S) (i j : Nat) (ds : List Reader) :
    run (share c) (frontier c s i j) ds =
      ((run (copies c) (advance c s i,advance c s j) ds).1,
        frontier c s (i+ds.count left) (j+ds.count right)) := by
  induction ds generalizing i j with
  | nil => rfl
  | cons d ds ih =>
    rw [run, step, ih, run]
    cases d <;> simp [bump, copies, advance_one, Nat.add_comm, Nat.add_left_comm]

theorem sharing (c : Coalgebra S A) (s : S) (ds : List Reader) :
    run (share c) (empty s) ds =
      ((run (copies c) (s,s) ds).1, frontier c s (ds.count left) (ds.count right)) := by
  have e := replay c s 0 0 ds
  rw [Nat.zero_add,Nat.zero_add] at e
  exact e

/-- The common seed and both positions witness the relation. It requires
no inverse for the source transition. -/
def Represents (c : Coalgebra S A) (s : S) (x : Shared S A) (y : S × S) : Prop :=
  ∃ i j, x = frontier c s i j ∧ y = (advance c s i,advance c s j)

def sharedMachine (c : Coalgebra S A) (s : S) : Initialized Reader (Reader × A) (Shared S A) :=
  ⟨fun (d,x) => share c x d,empty s⟩

def independent (c : Coalgebra S A) (s : S) : Initialized Reader (Reader × A) (S × S) :=
  ⟨fun (d,x) => copies c x d,(s,s)⟩

/-- The same comparison on infinite demand streams requires no fairness. -/
def square (c : Coalgebra S A) (s : S) :
    Relational.RelSquare (streamRep (Eq (α := Reader))) (streamRep (Eq (α := Reader × A))) :=
  solutionSquare (sharedMachine c s) (independent c s) Eq (Represents c s) Eq
    ⟨0,0,rfl,rfl⟩ (by
      rintro d _ _ _ rfl ⟨i,j,rfl,rfl⟩
      simp only [sharedMachine, independent, step]
      refine ⟨trivial,_,_,rfl,?_⟩
      cases d <;> simp [copies,bump,advance_one])

def select (r : Reader) (xs : List (Reader × A)) : List A :=
  xs.filterMap fun (d,a) => if d = r then some a else none

private theorem separate (c : Coalgebra S A) (s t : S) (ds : List Reader) (r : Reader) :
    select r (run (copies c) (s,t) ds).1 =
      unfold c (if r = left then s else t) (ds.count r) := by
  induction ds generalizing s t with
  | nil => rfl
  | cons d ds ih =>
    cases d <;> cases r <;> simp [run,copies,select,unfold] at ih ⊢ <;> apply ih

theorem per_reader_from (c : Coalgebra S A) (s : S) (i j : Nat) (ds : List Reader)
    (r : Reader) :
    select r (run (share c) (frontier c s i j) ds).1 =
      unfold c (advance c s (if r = left then i else j)) (ds.count r) := by
  rw [replay]
  cases r <;> exact separate _ _ _ _ _

theorem per_reader (c : Coalgebra S A) (s : S) (ds : List Reader) (r : Reader) :
    select r (run (share c) (empty s) ds).1 = unfold c s (ds.count r) := by
  have e := per_reader_from c s 0 0 ds r
  rw [ite_self] at e
  exact e

/-- Reify a silent transition as a clocked reply, so replay preserves
the time of every emission as well as the emitted values. -/
def clock (f : Producer S A) : Coalgebra S (Option A) := fun s =>
  match f s with
  | .inl (a,t) => (some a,t)
  | .inr t => (none,t)

def received (f : Producer S A) (s : S) (ds : List Reader) (r : Reader) : List A :=
  (select r (run (share (clock f)) (empty s) ds).1).filterMap id

private theorem clock_first {f : Producer S A} {s x k} (h : Evaluates f s x k) :
    (unfold (clock f) s k).filterMap id = [x.1] ∧ advance (clock f) s k = x.2 := by
  induction h with
  | done e => simp [unfold, advance, clock, e]
  | next e _ ih => simpa [unfold, advance, clock, e] using ih

theorem receive_delivery {f : Producer S A} {s xs t k} (h : Delivers f s xs t k)
    (ds : List Reader) (r : Reader) (demand : ds.count r = k) :
    received f s ds r = xs ∧ advance (clock f) s k = t := by
  rw [received, per_reader, demand]
  clear demand ds
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons e _ ih =>
    obtain ⟨out,next⟩ := clock_first e
    rw [unfold_add, advance_add, List.filterMap_append, out, next]
    exact ⟨congrArg (List.cons _) ih.1,ih.2⟩

open SquareKit PartialSpine SpineObservations

theorem observe_reader (f : Producer S A) (s : S) (ds : List Reader) (r : Reader) :
    openPrefix (received f s ds r) = Sequence.observe (Sequence.embed f) (ds.count r) s := by
  rw [received,per_reader]
  generalize ds.count r = n
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [unfold,Sequence.observe]
    cases e : f s with
    | inl x =>
      rcases x with ⟨a,t⟩
      simp only [Sequence.embed,clock,e,Sum.map_inl,List.filterMap_cons,id_eq,openPrefix_cons]
      exact congrArg (cons a) (ih t)
    | inr t =>
      simp only [Sequence.embed,clock,e,Sum.map_inr,List.filterMap_cons,id_eq]
      exact ih t

/-- All finite schedules recover exactly the original observation ideal.
An individual infinite schedule need not service both readers. -/
theorem meaning (f : Producer S A) (s : S) (r : Reader) (x : PartialSpine A) :
    x ∈ observations f s ↔ ∃ ds, x ≤ openPrefix (received f s ds r) := by
  rw [← Sequence.embed_square]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨List.replicate n r,by simpa [observe_reader] using h⟩
  · rintro ⟨ds,h⟩
    rw [observe_reader] at h
    exact ⟨_,h⟩

end Progress.Fanout
