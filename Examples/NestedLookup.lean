import Applications.Incremental.Projection

/-! First successful binding on a fixed path, with a compact relative read record. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.Nested
open Incremental.Lookup

inductive Entry where
  | stop
  | absent
  | binder (id : Nat)
  deriving DecidableEq, Repr

def lookupAt (depth : Nat) : Nat → Query Nat Entry (Option Nat)
  | 0 => .done none
  | n+1 => (Query.read depth).bind fun
    | .stop => .done none
    | .absent => lookupAt (depth+1) n
    | .binder i => .done (some i)

def paths : Projection Bool Nat Nat Entry where
  cell branch d := ([if branch then 1 else 2,0] : List Nat)[d]?
  stop := .stop

def root : Nat → Entry
  | 0 => .binder 90
  | _ => .absent

private theorem siblings :
    let q := lookupAt 0 3
    let old := fun i => q.run (paths.view root i)
    let edit := (1,Entry.binder 91)
    let updated := paths.restore q root old edit
    old true = old false ∧
      paths.footprint true (old true) = [1,0] ∧ paths.footprint false (old false) = [2,0] ∧
      (updated true).1 = some 91 ∧ updated false = old false ∧
      (updated true).1 ≠ (updated false).1 := by decide +kernel

private theorem same_relative :
    let q := lookupAt 0 3
    q.run (paths.view root true) = q.run (paths.view root false) := by
  intro q
  apply (paths.same_iff q root root true false).mpr
  intro k hk
  have h : k ∈ [0,1] := hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl <;> rfl

private theorem unchanged (v : Entry) :
    let q := lookupAt 0 3
    q.run (paths.view root false) = q.run (paths.view (change root (1,v)) false) := by
  intro q
  apply (paths.reuse q root _ false).mpr
  intro k hk
  have h : k ∈ [2,0] := hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl <;> rfl

private theorem separated :
    let q := lookupAt 0 3
    let y := change root (1,Entry.binder 91)
    q.run (paths.view y true) ≠ q.run (paths.view y false) := by
  intro q _
  apply paths.split_of_read q root true false (1,Entry.binder 91)
  · exact same_relative
  · unfold q; decide +kernel
  · unfold q; decide +kernel
  · decide +kernel

def scopes (name : String) : Projection (List Nat) Nat (Nat × String) Entry where
  cell path d := path[d]?.map fun i => (i,name)
  stop := .stop

def search (t : Nat × String → Entry) (name : String) : List Nat → Option Nat
  | [] => none
  | i::is =>
    match t (i,name) with
    | .binder id => some id
    | .stop => none
    | .absent => search t name is

theorem lookup_eq (t : Nat × String → Entry) (name : String) (path : List Nat)
    (d n : Nat) (h : path.length < d+n) :
    ((lookupAt d n).run ((scopes name).view t path)).1 = search t name (path.drop d) := by
  induction n generalizing d with
  | zero =>
    simp [lookupAt,Query.done,List.drop_eq_nil_of_le (show path.length ≤ d from by omega),search]
  | succ n ih =>
    by_cases hi : d < path.length
    · rw [List.drop_eq_getElem_cons hi,search,lookupAt]
      cases e : t (path[d], name) <;>
        simp [Query.bind,Query.read,Query.done,Projection.view,scopes,List.getElem?_eq_getElem hi,e]
      exact ih (d+1) (by omega)
    · simp [lookupAt,Query.bind,Query.done,Query.read,Projection.view,scopes,
        List.getElem?_eq_none (Nat.le_of_not_lt hi),List.drop_eq_nil_of_le (Nat.le_of_not_lt hi),search]

theorem after_edits (t : Nat × String → Entry) (name : String) (path : List Nat)
    (n : Nat) (h : path.length < n) (edits : List ((Nat × String) × Entry)) :
    let p := scopes name
    let q := lookupAt 0 n
    let s := (t,fun xs => q.run (p.view t xs))
    ((edits.foldl (p.step q) s).2 path).1 = search (edits.foldl change t) name path := by
  intro p q s
  rw [p.restored q s (fun _ => rfl) edits path]
  exact lookup_eq _ name path 0 n (by omega)

def code (t : Nat × String → Entry) (name : String) : List Nat → Nat × Entry
  | [] => (0,.stop)
  | i::is =>
    let e := t (i,name)
    if e = .absent then
      let c := code t name is
      (c.1+1,c.2)
    else (0,e)

def expand (d : Nat) : Nat × Entry → Record Nat Entry (Option Nat)
  | (0,e) => (match e with | .binder i => some i | _ => none,[(d,e)])
  | (n+1,e) =>
    let r := expand (d+1) (n,e)
    (r.1,(d,.absent)::r.2)

theorem exact_code (t : Nat × String → Entry) (name : String) (path : List Nat)
    (d n : Nat) (h : path.length < d+n) (pos : 0 < n) :
    (lookupAt d n).run ((scopes name).view t path) =
      expand d (code t name (path.drop d)) := by
  induction n generalizing d with
  | zero =>
    exfalso
    omega
  | succ n ih =>
    by_cases hi : d < path.length
    · rw [List.drop_eq_getElem_cons hi,code,lookupAt]
      cases e : t (path[d], name) <;>
        simp [Query.bind,Query.read,Query.done,Projection.view,scopes,List.getElem?_eq_getElem hi,e,expand]
      have a := ih (d+1) (by omega) (by omega)
      simp [scopes] at a
      simp only [a, and_self]
    · simp [lookupAt,Query.bind,Query.done,Query.read,Projection.view,scopes,expand,code,
        List.getElem?_eq_none (Nat.le_of_not_lt hi),List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)]

theorem suffix (t : Nat × String → Entry) (name : String) (l r : List Nat)
    (h : ∀ k ∈ l, t (k,name) = .absent) :
    code t name (l++r) = ((code t name r).1+l.length,(code t name r).2) := by
  induction l with
  | nil => simp
  | cons i is ih =>
    simp only [List.forall_mem_cons] at h
    simp [code,h.1,ih h.2,Nat.add_assoc]

/-- With a negative prefix untouched by this edit, the repaired row is
determined by a suffix search and the length of that prefix. -/
theorem repaired (x : Nat × String → Entry) (s : String) (l r : List Nat)
    (k n : Nat) (v : Entry) (bound : (l ++ r).length < n)
    (miss : ∀ i ∈ l, x (i,s) = .absent) (outside : k ∉ l) :
    let p := scopes s
    let q := lookupAt 0 n
    let y := change x ((k,s),v)
    let c := code y s r
    p.restore q x (fun path => q.run (p.view x path)) ((k,s),v) (l ++ r) =
      expand 0 (c.1+l.length,c.2) := by
  intro p q y c
  rw [p.restore_eq q x _ (fun _ => rfl)]
  have h : ∀ i ∈ l, y (i,s) = .absent := by
    intro i hi
    have ne : i ≠ k := by rintro rfl; contradiction
    simp [y,change,ne,miss i hi]
  rw [exact_code y s _ 0 n (by simpa using bound) (by omega), List.drop_zero, suffix _ _ l r h]

private theorem inserted (n : Nat) (h : 2 < n) :
    let x := fun (_ : Nat × String) => Entry.absent
    let p := scopes "x"
    let q := lookupAt 0 n
    p.restore q x (fun path => q.run (p.view x path)) ((1,"x"),.binder 42) [2,1] =
      (some 42,[(0,.absent),(1,.binder 42)]) := by
  apply Eq.trans (repaired (fun _ => .absent) "x" [2] [1] 1 n (.binder 42) h (fun _ _ => rfl) (by decide))
  decide +kernel

private theorem hidden (n : Nat) (h : 2 < n) :
    let x := fun (_ : Nat × String) => Entry.absent
    let edits := [((1,"x"),Entry.binder 42),((2,"x"),.binder 7),((1,"x"),.absent)]
    let p := scopes "x"
    let q := lookupAt 0 n
    let initial := (x,fun path => q.run (p.view x path))
    ((edits.foldl (p.step q) initial).2 [2,1]).1 = some 7 := by
  intro x edits p q initial
  exact after_edits x "x" [2,1] n h edits
end Examples.Nested
