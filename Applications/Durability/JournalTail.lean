import Applications.Search.PositiveTrie.Merge
import Applications.Durability.JournalIndex

/-! First-match indexing of a journal prefix with a short, newest-first
suffix. The ordered prefix itself can stay on separate storage. -/
namespace Durability.Publication.Journal
open Search

variable {P : Type}

structure Directory (P : Type) where
  table : Index P
  recent : List (Record P)

namespace Directory

def build (xs : List (Record P)) : Directory P := ⟨make xs,[]⟩

def find (d : Directory P) (k : Key) : Option (Record P) :=
  PositiveTrie.lookup (address k) d.table <|> Publication.lookup k d.recent.reverse

def Agrees (d : Directory P) (xs : List (Record P)) :=
  ∀ k, d.find k = Publication.lookup k xs

/-- A duplicate already indexed in the prefix wins. -/
def insertFirst (e : Record P) (t : Index P) : Index P :=
  if (PositiveTrie.lookup (address e.key) t).isSome then t else put e t

def sequential (d : Directory P) : Directory P :=
  ⟨d.recent.foldr insertFirst d.table,[]⟩

/-- Put the newest entry first, so the oldest copy wins. -/
def delta (xs : List (Record P)) : Index P :=
  xs.foldl (fun t e => put e t) (PositiveTrie.empty none)

theorem delta_eq (xs : List (Record P)) : delta xs = make xs.reverse := by
  simp [delta,make,List.foldr_reverse]

open PositiveTrie.SparseMap

def staged (d : Directory P) := stage d.table.1 d.table.2 (delta d.recent).2

def flush (d : Directory P) : Directory P :=
  ⟨(d.table.1,d.staged.tree),[]⟩

private theorem default_make (xs : List (Record P)) : (make xs).1 = none := by
  induction xs with
  | nil => rfl
  | cons e es ih => exact ih

private theorem batch (xs : List (Record P)) (t : Index P) :
    (t.1,PositiveTrie.SparseMap.overlay t.1 t.2 (make xs).2) = xs.foldl (fun u e => insertFirst e u) t := by
  induction xs generalizing t with
  | nil => simp [make,PositiveTrie.empty,PositiveTrie.SparseMap.overlay]
  | cons e es ih =>
    rw [List.foldl_cons,← ih]
    have m : (make (e :: es)).2 = add (address e.key) e (make es).2 := by
      change PositiveTrie.ins (make es).1 _ _ _ = _
      rw [default_make]
      rfl
    rw [m,overlay_add]
    unfold insertFirst fill PositiveTrie.lookup
    split <;> rfl

theorem flush_eq (d : Directory P) : d.flush = d.sequential := by
  simp only [flush,staged,delta_eq,stage_spec _ _ _ |>.1,batch,sequential,List.foldl_reverse]

theorem staged_bound (d : Directory P) :
    d.staged.reads ≤ (delta d.recent).2.numNodes ∧ d.staged.writes ≤ (delta d.recent).2.numNodes :=
  (stage_spec d.table.1 d.table.2 (delta d.recent).2).2.2

/-- Keep both roots and defer consolidation. -/
def layered (base batch : Index P) (k : Key) :=
  PositiveTrie.lookup (address k) base <|> PositiveTrie.lookup (address k) batch

theorem layered_eq (d : Directory P) (k : Key) :
    layered d.table (delta d.recent) k = d.find k := by
  simp only [layered,delta_eq,get_make,find]

theorem materialize (d : Directory P) (k : Key) :
    PositiveTrie.lookup (address k) d.flush.table = layered d.table (delta d.recent) k := by
  simp only [flush,staged,layered,PositiveTrie.lookup,delta_eq,default_make,
    (stage_spec _ _ _).1,look_overlay,PositiveTrie.SparseMap.find]

def add (period : Nat) (d : Directory P) (e : Record P) : Directory P :=
  let u : Directory P := ⟨d.table,e :: d.recent⟩
  if period ≤ u.recent.length then u.flush else u

theorem agrees_build (xs : List (Record P)) : (build xs).Agrees xs := by
  intro k
  simp [find,build,get_make,Publication.lookup]

private theorem get_insertFirst (e : Record P) (t : Index P) (k : Key) :
    PositiveTrie.lookup (address k) (insertFirst e t) =
      (PositiveTrie.lookup (address k) t <|> Publication.lookup k [e]) := by
  unfold insertFirst
  by_cases eq : e.key = k
  · subst k
    cases h : PositiveTrie.lookup (address e.key) t <;> simp [h,get_put,Publication.lookup]
  · split <;> simp [get_put,eq,Publication.lookup]

private theorem append (xs ys : List (Record P)) (k : Key) :
    Publication.lookup k (xs ++ ys) =
      (Publication.lookup k xs <|> Publication.lookup k ys) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append,Publication.lookup,ih]
    split <;> rfl

theorem agrees_batch (old xs : List (Record P)) :
    (Directory.mk (make old) xs.reverse).Agrees (old ++ xs) := by
  intro j
  simp only [find,get_make,List.reverse_reverse,append]

private theorem fold (xs : List (Record P)) (t : Index P) (k : Key) :
    PositiveTrie.lookup (address k) (xs.foldr insertFirst t) =
      (PositiveTrie.lookup (address k) t <|> Publication.lookup k xs.reverse) := by
  induction xs with
  | nil => simp [Publication.lookup]
  | cons e es ih =>
    simp only [List.foldr_cons,get_insertFirst,ih,List.reverse_cons,append]
    cases PositiveTrie.lookup (address k) t <;> rfl

theorem find_flush (d : Directory P) (k : Key) : d.flush.find k = d.find k := by
  simp [find,flush_eq,sequential,fold,Publication.lookup]

theorem Agrees.add {d : Directory P} {xs : List (Record P)} (h : d.Agrees xs)
    (period : Nat) (e : Record P) : (d.add period e).Agrees (xs ++ [e]) := by
  intro k
  simp only [Directory.add,append,← h k]
  split <;> try rw [find_flush]
  all_goals
    simp only [find,List.reverse_cons,append]
    cases PositiveTrie.lookup (address k) d.table <;> rfl

theorem recent_add (d : Directory P) (period : Nat) (e : Record P) :
    (d.add period e).recent.length ≤ period - 1 := by
  simp only [add]
  split
  · exact Nat.zero_le _
  · change (e :: d.recent).length ≤ period - 1
    omega

end Directory
end Durability.Publication.Journal
