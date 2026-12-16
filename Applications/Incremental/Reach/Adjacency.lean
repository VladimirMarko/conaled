import Applications.Incremental.Reach.Linked

/-! Independent membership and neighbor links per adjacency row.
An initially repeated key sends its row down the list path. -/
namespace Incremental.Reach
open Dijkstra.Store Siblings
variable {n : Nat}

structure Neighbors (n : Nat) where
  head : Option (Vertex n)
  prev : Pointers n
  next : Pointers n
  member : Marks n

namespace Neighbors
variable {d : Neighbors n} {xs : List (Vertex n)}

structure Shows (d : Neighbors n) (xs : List (Vertex n)) : Prop where
  head : d.head = xs.head?
  chain : Chain d.prev d.next none xs
  nodup : xs.Nodup
  mem : ∀ x, lookup d.member x = true ↔ x ∈ xs

def empty (n : Nat) : Neighbors n :=
  ⟨none,Vector.replicate n none,Vector.replicate n none,Vector.replicate n false⟩

theorem shows_empty (n : Nat) : Shows (empty n) [] := by
  constructor <;> simp [empty,Chain,lookup]

def push (d : Neighbors n) (x : Vertex n) : Neighbors n :=
  ⟨some x,write (set d.prev d.head (some x)) x none,write d.next x d.head,
    write d.member x true⟩

theorem Shows.push (h : Shows d xs) (x : Vertex n) (out : x ∉ xs) :
    Shows (d.push x) (x::xs) := by
  refine ⟨rfl,?_,List.nodup_cons.mpr ⟨out,h.nodup⟩,?_⟩
  · simp only [Neighbors.push,h.head]
    exact new_head h.chain h.nodup out
  · intro j
    by_cases e : x = j
    · subst j; simp [Neighbors.push,lookup_write]
    · simp [Neighbors.push,lookup_write,e,Ne.symm e,h.mem]

def cut (d : Neighbors n) (x : Vertex n) : Neighbors n :=
  let p := lookup d.prev x
  let q := lookup d.next x
  ⟨if p.isNone then q else d.head,set d.prev q p,set d.next p q,write d.member x false⟩

theorem Shows.cut (h : Shows d xs) (x : Vertex n) (m : x ∈ xs) :
    Shows (d.cut x) (xs.filter (· != x)) := by
  have ax := adjacent h.chain (by intro i e;cases e) m
  have first : lookup d.prev x = none ↔ xs.head? = some x := by
    simpa using first_iff h.chain m h.nodup
  refine ⟨?_,?_,h.nodup.filter _,?_⟩
  · simp only [Neighbors.cut,h.head,Option.isNone_iff_eq_none,first,
      head_skip h.chain h.nodup,skip]
  · apply chain_skip h.chain h.nodup x
    · intro j e
      have aj := adjacent h.chain (by intro k eq;cases eq) e
      simp only [Neighbors.cut,read_set,skip,show lookup d.next x = some j ↔
        lookup d.prev j = some x from ⟨ax.2 j,aj.1 x⟩]
    · intro j e
      have aj := adjacent h.chain (by intro k eq;cases eq) e
      simp only [Neighbors.cut,read_set,skip,show lookup d.prev x = some j ↔
        lookup d.next j = some x from ⟨ax.1 j,aj.2 x⟩]
  · intro j
    by_cases e : x = j
    · subst j; simp [Neighbors.cut,lookup_write]
    · simp [Neighbors.cut,lookup_write,e,Ne.symm e,h.mem]

end Neighbors

inductive Adjacency (n : Nat) where
  | repeated (xs : List (Vertex n))
  | indexed (d : Neighbors n)

namespace Adjacency

def Represents : Adjacency n → List (Vertex n) → Prop
  | .repeated ys,xs => ys = xs
  | .indexed d,xs => d.Shows xs

def build : List (Vertex n) → Adjacency n
  | [] => .indexed (.empty n)
  | x::xs =>
    match build xs with
    | .repeated _ => .repeated (x::xs)
    | .indexed d =>
      if lookup d.member x then .repeated (x::xs) else .indexed (d.push x)

theorem build_ok (xs : List (Vertex n)) : Represents (build xs) xs := by
  induction xs with
  | nil => exact Neighbors.shows_empty _
  | cons x xs ih =>
    rw [build]
    cases e : build xs with
    | repeated => rfl
    | indexed d =>
      rw [e] at ih
      change d.Shows xs at ih
      dsimp only
      split
      · rfl
      · rename_i no;exact ih.push x (mt (ih.mem x).mpr no)

def assign (x : Vertex n) (b : Bool) (xs : List (Vertex n)) :=
  if b then if x ∈ xs then xs else x::xs else xs.filter (· != x)

def update (x : Vertex n) (b : Bool) : Adjacency n → Adjacency n
  | .repeated xs => .repeated (assign x b xs)
  | .indexed d =>
    if lookup d.member x then if b then .indexed d else .indexed (d.cut x)
    else if b then .indexed (d.push x) else .indexed d

theorem update_ok {r : Adjacency n} {xs : List (Vertex n)}
    (h : Represents r xs) (x : Vertex n) (b : Bool) :
    Represents (update x b r) (assign x b xs) := by
  cases r with
  | repeated ys => cases (show ys = xs from h);rfl
  | indexed d =>
    change d.Shows xs at h
    by_cases m : x ∈ xs
    · cases b <;> simp only [update,assign,h.mem,m,ite_true,Bool.false_eq_true,ite_false]
      · exact h.cut x m
      · exact h
    · have same : xs.filter (· != x) = xs := List.filter_eq_self.mpr (by
        intro j e; simp; rintro rfl;contradiction)
      cases b <;> simp only [update,assign,h.mem,m,ite_true,Bool.false_eq_true,ite_false,same]
      · exact h
      · exact h.push x m

end Adjacency

end Incremental.Reach
