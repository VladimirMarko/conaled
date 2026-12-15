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

def flush (d : Directory P) : Directory P :=
  ⟨d.recent.foldr insertFirst d.table,[]⟩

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

private theorem fold (xs : List (Record P)) (t : Index P) (k : Key) :
    PositiveTrie.lookup (address k) (xs.foldr insertFirst t) =
      (PositiveTrie.lookup (address k) t <|> Publication.lookup k xs.reverse) := by
  induction xs with
  | nil => simp [Publication.lookup]
  | cons e es ih =>
    simp only [List.foldr_cons,get_insertFirst,ih,List.reverse_cons,append]
    cases PositiveTrie.lookup (address k) t <;> rfl

theorem find_flush (d : Directory P) (k : Key) : d.flush.find k = d.find k := by
  simp [find,flush,fold,Publication.lookup]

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
