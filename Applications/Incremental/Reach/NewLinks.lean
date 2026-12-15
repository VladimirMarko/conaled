import Applications.Incremental.Reach.Detached

/-! Record just the newly discovered links and supply the omitted suffix in the proof. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat} {s : Vertex n} {e : Edges n} {f : Forest n} {a : Edit n}

abbrev Arc (n : Nat) := Vertex n × Vertex n

def Forest.withPast (z : Forest n) (ls : List (Arc n)) :=
  {z with links := z.links ++ ls}

def Agenda.withPast (z : Agenda n) (ls : List (Arc n)) :=
  {z with forest := z.forest.withPast ls}

namespace Agenda
variable (ls : List (Arc n))

theorem add_past (i j : Vertex n) (z : Agenda n) :
    add i j (z.withPast ls) = (add i j z).withPast ls := by
  by_cases h : lookup z.forest.seen j = true <;>
    simp [add,withPast,Forest.withPast,h,Forest.attach]

theorem grow_past (i : Vertex n) (row : List (Vertex n)) (z : Agenda n) :
    grow i row (z.withPast ls) = (grow i row z).withPast ls := by
  induction row generalizing z with
  | nil => rfl
  | cons j row ih => rw [grow,grow,add_past,ih]

theorem run_past (g : Rows n) (fuel : Nat) (z : Agenda n) :
    run g fuel (z.withPast ls) = (run g fuel z).withPast ls := by
  induction fuel generalizing z with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t,_|⟨i,q⟩⟩ := z
    · rfl
    · change run g k (grow i (lookup g i) (withPast ⟨t,q⟩ ls)) = _
      rw [grow_past,ih];rfl

theorem enter_past (b : Marks n) (xs : List (Arc n)) (z : Agenda n) :
    enter b xs (z.withPast ls) = (enter b xs z).withPast ls := by
  induction xs generalizing z with
  | nil => rfl
  | cons p xs ih =>
    rw [enter, enter]
    unfold edgeSeed
    split
    · rw [add_past,ih]
    · exact ih _
end Agenda

def connect (c : Rows n) (ls : List (Arc n)) :=
  accum (fun xs x => x::xs) c ls

theorem connect_eq (c : Rows n) (ls : List (Arc n)) (i j : Vertex n) :
    edges (connect c ls) i j ↔ edges c i j ∨ chosen ls i j := by
  unfold edges connect
  rw [accum_lookup]
  simp [chosen,valuesAt,or_comm]

theorem Rooted.unique_links (h : Rooted s e f) : f.links.Nodup := by
  induction h with
  | root => exact .nil
  | attach prev _ fresh _ ih =>
    exact List.nodup_cons.mpr ⟨fun m => fresh (prev.targets m),ih⟩

def DistinctRows (c : Rows n) := ∀ i, (lookup c i).Nodup

theorem DistinctRows.connect {c : Rows n} (ok : DistinctRows c) {ls : List (Arc n)}
    (nd : ls.Nodup) (sep : ∀ p ∈ ls, ¬ edges c p.1 p.2) :
    DistinctRows (Reach.connect c ls) := by
  induction ls generalizing c with
  | nil => exact ok
  | cons p ps ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    let t := Reach.connect c [p]
    have tnd : DistinctRows t := by
      intro i
      change (lookup (write c p.1 (p.2 :: lookup c p.1)) i).Nodup
      rw [lookup_write]
      split
      · exact List.nodup_cons.mpr ⟨sep p List.mem_cons_self,ok _⟩
      · exact ok _
    apply ih tnd tail
    intro q mem
    rw [connect_eq]
    exact fun h => h.elim (sep q (.tail _ mem)) (fun e =>
      out (by simpa [show q = p from by simpa [chosen] using e] using mem))

theorem DistinctRows.drop {c : Rows n} (ok : DistinctRows c)
    (del : a.present = false) (ds : List (Vertex n)) :
    DistinctRows (dropKids ds a c) := by
  intro i
  simp only [dropKids,lookup_wipe,install,del,Bool.false_eq_true,ite_false,lookup_write]
  split
  · exact .nil
  · split
    · exact (ok _).filter _
    · exact ok _

structure Family (n : Nat) where
  seen : Marks n
  parent : Store n (Option (Vertex n))
  child : Rows n

def Family.withLinks (d : Family n) (ls : List (Arc n)) : Forest n := ⟨d.seen,d.parent,ls⟩

def Family.finish (c : Rows n) (t : Forest n) : Family n :=
  ⟨t.seen,t.parent,connect c t.links⟩

def Family.Good (s : Vertex n) (e : Edges n) (d : Family n) :=
  ∃ ls, Certified s e (d.withLinks ls) ∧ edges d.child = chosen ls ∧ DistinctRows d.child

theorem Family.finish_good {c : Rows n} {ls : List (Arc n)}
    (hc : edges c = chosen ls) (nd : DistinctRows c) (cert : Certified s e (f.withPast ls)) :
    Good s e (finish c f) := by
  obtain ⟨fresh,_,sep⟩ := List.nodup_append.mp
    (show (f.links ++ ls).Nodup from cert.rooted.unique_links)
  have rows : DistinctRows (connect c f.links) := by
    apply nd.connect fresh
    intro p mem
    rw [hc]
    exact fun g => sep p mem p g rfl
  refine ⟨f.links ++ ls,cert,?_,rows⟩
  funext i j
  change edges (connect c f.links) i j = _
  rw [propext (connect_eq _ _ _ _),hc]
  simp [chosen,or_comm]

def Family.init (s : Vertex n) (g : Rows n) :=
  finish (Vector.replicate n []) (discover s g)

theorem Family.init_good (s : Vertex n) (g : Rows n) :
    Good s (edges g) (init s g) := by
  apply finish_good (ls := [])
  · funext i j
    simp [edges,lookup,chosen]
  · intro i; simp [lookup]
  · simpa [Forest.withPast] using discover_spec s g

theorem addition_past (t : Forest n) (a : Edit n) (ls : List (Arc n)) :
    addition (t.withPast ls) a = (addition t a).withPast ls := by
  unfold addition
  simp only [show (t.withPast ls).seen = t.seen from rfl]
  split
  · exact Agenda.add_past ls a.src a.dst ⟨t,[]⟩
  · rfl

end Incremental.Reach
