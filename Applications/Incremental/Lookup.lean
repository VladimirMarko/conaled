import Applications.Incremental.Affected
import Applications.Selection.CoordinateQueries

/-! Cache complete resolution records by their actual reads, including negative answers. -/
set_option autoImplicit false
set_option warningAsError true

namespace Incremental.Lookup
open Applications.Selection.CoordinateQueries

/-- Agreement on the cells consulted in one run preserves both its answer
and the read sequence that justifies using it again. -/
structure Query (K V A : Type) where
  run : (K → V) → A × List (K × V)
  answers : ∀ x k v, (k,v) ∈ (run x).2 → v = x k
  replay : ∀ x y, (∀ k ∈ (run x).2.map Prod.fst, x k = y k) → run x = run y

namespace Query
variable {K V A B : Type}

def done (a : A) : Query K V A where
  run _ := (a,[])
  answers _ _ _ h := by simp at h
  replay _ _ _ := rfl

def read (k : K) : Query K V V where
  run x := (x k,[(k,x k)])
  answers x i v h := by simp at h;rcases h with ⟨rfl,rfl⟩;rfl
  replay x y h := by simp only [h k (by simp)]

def bind (q : Query K V A) (next : A → Query K V B) : Query K V B where
  run x :=
    let a := q.run x
    let b := (next a.1).run x
    (b.1,a.2++b.2)
  answers x k v h := by
    rcases List.mem_append.mp h with h | h
    · exact q.answers x k v h
    · exact (next (q.run x).1).answers x k v h
  replay x y h := by
    simp only [List.map_append] at h
    have u := q.replay x y (fun k hk => h k (List.mem_append_left _ hk))
    have v := (next (q.run x).1).replay x y (fun k hk => h k (List.mem_append_right _ hk))
    simp only [← u,v]

def ofRuns {n : Nat} (p : Protocol n V A) (f : (Fin n → V) → A × Transcript n V)
    (run : ∀ x, Runs p x [] (f x).2 (f x).1) : Query (Fin n) V A where
  run := f
  answers x := (run x).answers
  replay x y h := by
    have e := ((run x).replay h).deterministic (run y)
    exact Prod.ext e.2 e.1

/-- For the same query, exact record reuse is equivalent to agreement on
the old read keys. The converse relies on retaining the values read. -/
theorem record_eq_iff (q : Query K V A) (x y : K → V) :
    q.run x = q.run y ↔ ∀ k ∈ (q.run x).2.map Prod.fst, x k = y k := by
  refine ⟨?_,q.replay x y⟩
  intro h k hk
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp hk
  exact (q.answers x j v hv).symm.trans (q.answers y j v (h ▸ hv))

end Query

open Ordered Postings Postings.LocalFirst Postings.Affected
variable {K V A I : Type}

def bits (slot : K → Nat) : List (K × V) → Nat
  | [] => 0
  | (k,_) :: rest => 2^slot k ||| bits slot rest

theorem marked (slot : K → Nat) (i : Nat) (xs : List (K × V)) :
    (bits slot xs).testBit i = true ↔ ∃ k ∈ xs.map Prod.fst, slot k = i := by
  induction xs with
  | nil => simp [bits]
  | cons a as ih => simp [bits,Nat.testBit_or,Nat.testBit_two_pow,ih,or_and_right,exists_or]

abbrev Record (K V A : Type) := A × List (K × V)
abbrev Mark (K V A : Type) := First (Record K V A) × Bits
abbrev Cache (I K V A : Type) := Segment I (Mark K V A)
variable (slot : K → Nat) (q : I → Query K V A)

def weigh (x : K → V) (i : I) : Mark K V A :=
  let r := (q i).run x
  (⟨1,some (0,r)⟩,⟨bits slot r.2⟩)

theorem stable (x y : K → V) (k : K) (away : ∀ j, j ≠ k → x j = y j)
    (i : I) (off : miss (slot k) (weigh slot q x i)) :
    weigh slot q x i = weigh slot q y i := by
  have same := (q i).replay x y (by
    intro j hj
    apply away j
    rintro rfl
    have h := (marked slot (slot j) ((q i).run x).2).mpr ⟨j,hj,rfl⟩
    simp [miss,weigh,h] at off)
  simp only [weigh,same]

def collect : Cache I K V A → List (Record K V A) → List (Record K V A)
  | .empty, acc => acc
  | .leaf _ v, acc => match v.1.event with | some (_,r) => r::acc | none => acc
  | .node _ _ l r, acc => collect l (collect r acc)

theorem reads {t : Cache I K V A} {is : List I} {x : K → V}
    (h : t.Represents (weigh slot q x) is) (acc : List (Record K V A)) :
    collect t acc = is.map (fun i => (q i).run x) ++ acc := by
  induction h generalizing acc with
  | empty | leaf => rfl
  | join _ _ l r => simp only [Segment.join,collect,l,r,List.map_append,List.append_assoc]

variable [DecidableEq K]

def change (x : K → V) (d : K × V) := Function.update x d.1 d.2

def revise (s : (K → V) × Cache I K V A) (d : K × V) :=
  let y := change s.1 d
  (y,s.2.reweight (weigh slot q y) (miss (slot d.1)))

theorem history {s : (K → V) × Cache I K V A} {is : List I}
    (h : s.2.Represents (weigh slot q s.1) is) (ds : List (K × V)) :
    let z := ds.foldl (revise slot q) s
    let y := ds.foldl change s.1
    z.2.Represents (weigh slot q y) is ∧
      collect z.2 [] = is.map (fun i => (q i).run y) := by
  induction ds generalizing s with
  | nil => exact ⟨h, by simpa using reads slot q h []⟩
  | cons d ds ih =>
    apply ih (s := revise slot q s d)
    exact (Segment.Represents.reweight h (stable slot q _ (change s.1 d) d.1
      (fun j hj => (Function.update_of_ne hj _ _).symm)) (miss_mul _)).1

end Incremental.Lookup
