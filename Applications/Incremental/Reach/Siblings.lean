import Applications.Incremental.Reach.Branch

/-! One pair of sibling pointers per vertex. Only children reachable from
a row head constrain the pointers. Reading a row follows its original order. -/
namespace Incremental.Reach
open Dijkstra.Store
variable {n : Nat}
abbrev Pointers (n : Nat) := Store n (Option (Vertex n))

structure Siblings (n : Nat) where
  first : Pointers n
  prev : Pointers n
  next : Pointers n

namespace Siblings

def Chain (p q : Pointers n) : Option (Vertex n) → List (Vertex n) → Prop
  | _, [] => True
  | b, x :: xs => lookup p x = b ∧ lookup q x = xs.head? ∧ Chain p q (some x) xs

def Shows (d : Siblings n) (r : Rows n) :=
  ∀ i, lookup d.first i = (lookup r i).head? ∧ Chain d.prev d.next none (lookup r i)

def grow (q : Pointers n) (i : Vertex n) :
    Nat → Option (Vertex n) → Agenda n → Agenda n
  | 0,_,z => z
  | _+1,none,z => z
  | k+1,some j,z => grow q i k (lookup q j) (Agenda.add i j z)

theorem grow_eq {p q : Pointers n} {xs : List (Vertex n)} {b : Option (Vertex n)}
    (h : Chain p q b xs) (i : Vertex n) (z : Agenda n) {k : Nat} (bound : xs.length ≤ k) :
    grow q i k xs.head? z = Agenda.grow i xs z := by
  induction xs generalizing b z k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    simp only [Chain] at h
    cases k with
    | zero => simp at bound
    | succ k =>
      simp only [List.head?_cons,grow,h.2.1,Agenda.grow]
      exact ih h.2.2 _ (by simpa using bound)

def run (d : Siblings n) : Nat → Agenda n → Forest n
  | 0,z => z.forest
  | _+1,⟨t,[]⟩ => t
  | fuel+1,⟨t,i::q⟩ => run d fuel (grow d.next i n (lookup d.first i) ⟨t,q⟩)

theorem run_eq {d : Siblings n} {c : Rows n} (h : Shows d c) (nd : DistinctRows c)
    (k : Nat) (z : Agenda n) : run d k z = Agenda.run c k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t,_|⟨i,q⟩⟩ := z
    · rfl
    · have le : (lookup c i).length ≤ n := by simpa using (nd i).length_le_card
      rw [run, Agenda.run, ih, (h i).1, grow_eq (h i).2 i _ le]

def set (v : Pointers n) (k a : Option (Vertex n)) : Pointers n :=
  match k with
  | none => v
  | some j => write v j a

theorem read_set (v : Pointers n) (k a : Option (Vertex n)) (i : Vertex n) :
    lookup (set v k a) i = if k = some i then a else lookup v i := by
  cases k <;> simp [set,lookup_write,eq_comm]

/-- Remove a known member. A stale pointer in its own slot is harmless
until reattachment, which overwrites both pointers. -/
def unlink (d : Siblings n) (i x : Vertex n) : Siblings n :=
  let p := lookup d.prev x
  let q := lookup d.next x
  let heads := if p.isNone then write d.first i q else d.first
  ⟨heads,set d.prev q p,set d.next p q⟩

def skip (v : Pointers n) (x : Vertex n) (a : Option (Vertex n)) :=
  if a = some x then lookup v x else a

variable {p q : Pointers n} {x : Vertex n} {xs : List (Vertex n)} {b : Option (Vertex n)}

theorem head_skip (h : Chain p q b xs) (nd : xs.Nodup) (x : Vertex n) :
    (xs.filter (· != x)).head? = skip q x xs.head? := by
  cases xs with
  | nil => simp [skip]
  | cons y ys =>
    simp only [Chain] at h
    by_cases he : y = x
    · subst y
      have no := (List.nodup_cons.mp nd).1
      have eq : ys.filter (· != x) = ys := List.filter_eq_self.mpr (by
        intro i m; simp; rintro rfl; contradiction)
      simp [skip,h.2.1,eq]
    · simp [skip,he]

theorem chain_skip (h : Chain p q b xs) (nd : xs.Nodup) (x : Vertex n) (p' q' : Pointers n)
    (hp : ∀ i ∈ xs, lookup p' i = skip p x (lookup p i))
    (hq : ∀ i ∈ xs, lookup q' i = skip q x (lookup q i)) :
    Chain p' q' (skip p x b) (xs.filter (· != x)) := by
  induction xs generalizing b with
  | nil => trivial
  | cons y ys ih =>
    simp only [Chain] at h
    obtain ⟨np,tail⟩ := List.nodup_cons.mp nd
    have rest := ih h.2.2 tail (fun i m => hp i (List.mem_cons_of_mem _ m))
      (fun i m => hq i (List.mem_cons_of_mem _ m))
    by_cases eq : y = x
    · subst y
      have skip_b : skip p x b = b := by simp [skip,h.1]
      rw [skip_b]
      simpa [skip,h.1] using rest
    · simp only [List.filter_cons, bne_iff_ne,ite_eq_left eq,Chain]
      refine ⟨(hp _ List.mem_cons_self).trans (by rw [h.1]),
        (hq _ List.mem_cons_self).trans (by rw [h.2.1,head_skip h.2.2 tail]),?_⟩
      simpa [skip,eq] using rest

theorem adjacent (h : Chain p q b xs) (hb : ∀ i, b = some i → lookup q i = xs.head?)
    (m : x ∈ xs) :
    (∀ i, lookup p x = some i → lookup q i = some x) ∧
    (∀ i, lookup q x = some i → lookup p i = some x) := by
  induction xs generalizing b with
  | nil => cases m
  | cons y ys ih =>
    simp only [Chain] at h
    rcases List.mem_cons.mp m with rfl | tail
    · refine ⟨fun i e => hb i (h.1.symm.trans e),?_⟩
      intro i hi
      rw [h.2.1] at hi
      cases ys with
      | nil => cases hi
      | cons w ws =>
        simp only [List.head?_cons,Option.some.injEq] at hi
        subst w
        exact h.2.2.1
    · exact ih h.2.2 (by rintro i hi; cases hi; exact h.2.1) tail

theorem first_iff (h : Chain p q b xs) (m : x ∈ xs) (nd : xs.Nodup) :
    lookup p x = none ↔ b = none ∧ xs.head? = some x := by
  induction xs generalizing b with
  | nil => cases m
  | cons y ys ih =>
    simp only [Chain] at h
    rcases List.mem_cons.mp m with rfl | tail
    · simp [h.1]
    · obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
      have ne : y ≠ x := by rintro rfl; contradiction
      simp [ih h.2.2 tail nd',ne]

theorem unlink_shows {d : Siblings n} {r : Rows n} (h : Shows d r)
    (nd : DistinctRows r) (a : Edit n) (del : a.present = false)
    (own : ∀ i, a.dst ∈ lookup r i ↔ i = a.src) :
    Shows (unlink d a.src a.dst) (install r a) := by
  have m := (own _).mpr rfl
  have ax := adjacent (h _).2 (by intro i e; cases e) m
  have first : lookup d.prev a.dst = none ↔ (lookup r a.src).head? = some a.dst := by
    simpa using first_iff (h _).2 m (nd _)
  intro i
  have row : lookup (install r a) i = (lookup r i).filter (· != a.dst) := by
    simp only [install,del,Bool.false_eq_true,ite_false,lookup_write]
    split
    · subst i; rfl
    · exact (List.filter_eq_self.mpr (by
        intro j e
        simp; rintro rfl; grind)).symm
  rw [row]
  constructor
  · rw [head_skip (h i).2 (nd i)]
    simp only [unlink,skip,Option.isNone_iff_eq_none,first]
    by_cases e : i = a.src
    · subst i; split <;> simp_all [lookup_write,(h a.src).1]
    · have neg : (lookup r i).head? ≠ some a.dst :=
        fun eq => e ((own i).mp (List.mem_of_mem_head? eq))
      rw [ite_eq_right neg]; split <;> simp [lookup_write,Ne.symm e,(h i).1]
  · refine chain_skip (h i).2 (nd i) a.dst _ _ ?_ ?_
    · intro j e
      have aj := adjacent (h i).2 (by intro k eq; cases eq) e
      simp only [unlink,read_set,skip,show lookup d.next a.dst = some j ↔
        lookup d.prev j = some a.dst from ⟨ax.2 j,aj.1 a.dst⟩]
    · intro j e
      have aj := adjacent (h i).2 (by intro k eq; cases eq) e
      simp only [unlink,read_set,skip,show lookup d.prev a.dst = some j ↔
        lookup d.next j = some a.dst from ⟨ax.1 j,aj.2 a.dst⟩]

def prepend (d : Siblings n) (i x : Vertex n) : Siblings n :=
  let q := lookup d.first i
  ⟨write d.first i (some x),write (set d.prev q (some x)) x none,write d.next x q⟩

theorem Chain.replace {p' q' : Pointers n} (h : Chain p q b xs)
    (hp : ∀ i ∈ xs, lookup p' i = lookup p i)
    (hq : ∀ i ∈ xs, lookup q' i = lookup q i) :
    Chain p' q' b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons i xs ih =>
    simp only [Chain] at h ⊢
    exact ⟨(hp _ List.mem_cons_self).trans h.1,(hq _ List.mem_cons_self).trans h.2.1,
      ih h.2.2 (fun j m => hp j (List.mem_cons_of_mem _ m))
        (fun j m => hq j (List.mem_cons_of_mem _ m))⟩

theorem new_head (h : Chain p q none xs) (nd : xs.Nodup) (absent : x ∉ xs) :
    Chain (write (set p xs.head? (some x)) x none) (write q x xs.head?) none (x::xs) := by
  simp only [Chain,lookup_write,ite_true]
  cases xs with
  | nil => trivial
  | cons y ys =>
    simp only [List.mem_cons,not_or] at absent
    simp only [Chain] at h ⊢
    simp only [List.head?_cons,lookup_write,absent.1,ite_false,read_set,ite_true,h.2.1,true_and]
    apply h.2.2.replace
    · intro i m
      have ne : x ≠ i := by rintro rfl; exact absent.2 m
      have ny : y ≠ i := by rintro rfl; exact (List.nodup_cons.mp nd).1 m
      simp [lookup_write,read_set,ne,ny]
    · intro i m
      have ne : x ≠ i := by rintro rfl; exact absent.2 m
      simp [lookup_write,ne]

def Single (r : Rows n) := ∀ i j k, k ∈ lookup r i → k ∈ lookup r j → i = j

theorem prepend_shows {d : Siblings n} {r : Rows n} (h : Shows d r) (nd : DistinctRows r)
    (own : Single r) (i x : Vertex n) (fresh : ∀ j, x ∉ lookup r j) :
    Shows (d.prepend i x) (write r i (x :: lookup r i)) := by
  intro j
  simp only [prepend,lookup_write,(h i).1]
  split
  · subst j
    exact ⟨rfl,new_head (h i).2 (nd i) (fresh i)⟩
  · rename_i ne
    refine ⟨(h j).1,(h j).2.replace ?_ ?_⟩
    · intro y hy
      have xy : x ≠ y := by rintro rfl; exact fresh j hy
      have out : (lookup r i).head? ≠ some y :=
        fun a => ne (own i j y (List.mem_of_mem_head? a) hy)
      simp [lookup_write,xy,read_set,out]
    · intro y hy
      have xy : x ≠ y := by rintro rfl; exact fresh j hy
      simp [lookup_write,xy]

def record (d : Siblings n) (ls : List (Arc n)) :=
  ls.foldl (fun t a => t.prepend a.1 a.2) d

theorem record_shows {d : Siblings n} {r : Rows n} (h : Shows d r)
    (nd : DistinctRows r) (ls : List (Arc n)) (uniq : ls.Nodup)
    (sep : ∀ a ∈ ls, ¬edges r a.1 a.2) (own : Single (connect r ls)) :
    Shows (d.record ls) (connect r ls) := by
  induction ls generalizing d r with
  | nil => exact h
  | cons a more ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp uniq
    have old (i j) (m : j ∈ lookup r i) : j ∈ lookup (connect r (a::more)) i :=
      (connect_eq _ _ _ _).mpr (.inl m)
    have pre : Single r := fun i j k u v => own i j k (old i k u) (old j k v)
    have fresh : ∀ i, a.2 ∉ lookup r i := by
      intro i mem
      have eq := own i a.1 a.2 (old i _ mem)
        ((connect_eq _ _ _ _).mpr (.inr (show (a.1,a.2) ∈ a :: more from List.mem_cons_self)))
      subst i
      exact sep a List.mem_cons_self mem
    have dis := nd.connect (ls := [a]) (by simp) (by
      intro j mem; simp only [List.mem_singleton] at mem; subst j
      exact sep a List.mem_cons_self)
    apply ih (prepend_shows h nd pre a.1 a.2 fresh) dis tail _ own
    intro b mem live
    rcases (connect_eq r [a] b.1 b.2).mp live with prev|same
    · exact sep b (List.mem_cons_of_mem _ mem) prev
    · have eq : b = a := by simpa [chosen] using same
      subst b
      contradiction

def empty (n : Nat) : Siblings n :=
  let v := Vector.replicate n none
  ⟨v,v,v⟩

def cut (d : Siblings n) (ds : List (Vertex n)) (a : Edit n) :=
  let w := unlink d a.src a.dst
  {w with first := wipe none ds w.first}

theorem cut_shows {d : Siblings n} {r : Rows n} (h : Shows d r)
    (nd : DistinctRows r) (a : Edit n) (del : a.present = false)
    (own : ∀ i, a.dst ∈ lookup r i ↔ i = a.src) (ds : List (Vertex n)) :
    Shows (cut d ds a) (dropKids ds a r) := by
  intro i
  simp only [cut,dropKids,lookup_wipe]
  split
  · exact ⟨rfl,trivial⟩
  · exact unlink_shows h nd a del own i

theorem finish_shows {s : Vertex n} {e : Edges n} {d : Siblings n} {r : Rows n}
    {old : List (Arc n)} {f : Forest n}
    (h : Shows d r) (hc : edges r = chosen old) (nd : DistinctRows r)
    (ok : Certified s e (f.withPast old)) :
    Shows (d.record f.links) (Family.finish r f).child := by
  obtain ⟨fresh,_,sep⟩ := List.nodup_append.mp
    (show (f.links ++ old).Nodup from ok.rooted.unique_links)
  apply record_shows h nd f.links fresh
  · intro p mem
    rw [hc]
    exact fun g => sep p mem p g rfl
  · have parent (i j : Vertex n) : edges (connect r f.links) i j ↔
        lookup (f.withPast old).parent j = some i := by
      rw [← ok.rooted.link_iff,connect_eq,hc]
      simp [Forest.withPast,chosen,or_comm]
    exact fun i j k u v => Option.some.inj (((parent i k).mp u).symm.trans ((parent j k).mp v))

end Siblings

end Incremental.Reach
