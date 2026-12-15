import Applications.Incremental.Reach.Guide

/-! Paths in the old discovery tree determine exactly which vertices
need reconsideration. The surviving links need no reordering. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat} {s : Vertex n} {e : Edges n} {f : Forest n} {a : Edit n}

theorem Rooted.link_iff (h : Rooted s e f) (i j : Vertex n) :
    chosen f.links i j ↔ lookup f.parent j = some i := by
  induction h with
  | root => simp [singleton,chosen,lookup]
  | @attach t u v prev _ fresh _ ih =>
    by_cases eq : v = j
    · subst j
      have ne : ¬chosen t.links i v := fun m => fresh (prev.targets m)
      simp [Forest.attach,chosen,lookup_write,show (i,v) ∉ t.links from ne,eq_comm]
    · simp [Forest.attach,chosen,lookup_write,eq,Ne.symm eq,← ih]

theorem Rooted.not_root (h : Rooted s e f) {i : Vertex n} : ¬chosen f.links i s := by
  induction h with
  | root => simp [chosen,singleton]
  | @attach t u v prev _ fr _ ih =>
    have ne : v ≠ s := fun eq => fr (eq ▸ prev.root_mem)
    simp [chosen,Forest.attach,ne.symm,show (i,s) ∉ t.links from ih]

theorem Rooted.detached_iff (h : Rooted s e f) (del : a.present = false)
    (hit : lookup f.parent a.dst = some a.src) (v : Vertex n) :
    v ∈ paths a.dst (chosen f.links) ↔
      v ∈ marked f.seen ∧ v ∉ marked (prune s a f.links).seen := by
  rw [h.prune_eq a del]
  constructor
  · intro p
    induction p with
    | refl =>
      refine ⟨h.parent_seen hit,fun r => ?_⟩
      rcases ReflTransGen.cases_tail r with eq|⟨i,_,ed⟩
      · exact h.not_root (i := a.src) (by rw [← eq];exact (h.link_iff _ _).mpr hit)
      · have key := (h.link_iff _ _).mp (delete_le _ del _ _ ed)
        rw [hit] at key
        simp [revise,del,Option.some.inj key] at ed
    | @tail i j pre ed ih =>
      refine ⟨h.targets ed,fun r => ?_⟩
      rcases ReflTransGen.cases_tail r with eq|⟨k,q,last⟩
      · exact h.not_root (eq.symm ▸ ed)
      · have key := Option.some.inj (((h.link_iff _ _).mp ed).symm.trans
          ((h.link_iff _ _).mp (delete_le _ del _ _ last)))
        exact ih.2 (key.symm ▸ q)
  · rintro ⟨old,out⟩
    have p := (h.lift le_rfl).sound old
    clear old
    induction p with
    | refl => exact False.elim (out .refl)
    | @tail i j pre ed ih =>
      by_cases same : i = a.src ∧ j = a.dst
      · rw [same.2]; exact .refl
      · exact ReflTransGen.tail (ih fun pi => out (ReflTransGen.tail pi (by simp [revise,same,ed]))) ed

theorem Rooted.edges_exist (h : Rooted s e f) : chosen f.links ≤ e := by
  intro i j ed
  induction h with
  | root => simp [singleton,chosen] at ed
  | attach _ _ _ edge ih =>
    rcases List.mem_cons.mp ed with eq|old
    · cases eq; exact edge
    · exact ih old

theorem Rooted.has_parent (h : Rooted s e f) {v : Vertex n} (mem : v ∈ marked f.seen)
    (ne : v ≠ s) : ∃ i, chosen f.links i v := by
  rcases ReflTransGen.cases_tail ((h.lift le_rfl).sound mem) with eq|⟨i,_,last⟩
  · contradiction
  · exact ⟨i,last⟩

theorem Rooted.intact_iff (h : Rooted s e f) (del : a.present = false) (i j : Vertex n) :
    chosen (prune s a f.links).links i j ↔
      chosen f.links i j ∧ j ∈ marked (prune s a f.links).seen := by
  have r := ((h.lift le_rfl).prune_spec a).1
  have sub := r.edges_exist.trans (delete_le _ del)
  constructor
  · exact fun m => ⟨sub i j m,r.targets m⟩
  · rintro ⟨m,mem⟩
    obtain ⟨k,edge⟩ := r.has_parent mem (fun eq => h.not_root (eq ▸ m))
    have eq := Option.some.inj (((h.link_iff _ _).mp m).symm.trans
      ((h.link_iff _ _).mp (sub k j edge)))
    exact eq.symm ▸ edge

def vertices (s : Vertex n) (f : Forest n) := s :: f.links.map Prod.snd

theorem Rooted.vertices_iff (h : Rooted s e f) (v : Vertex n) :
    v ∈ vertices s f ↔ v ∈ marked f.seen := by
  induction h with
  | root => simp [vertices,singleton,mem_flag,marked_clear]
  | attach _ _ _ _ ih =>
    simp only [Forest.attach,mem_flag,← ih, vertices,List.map_cons,List.mem_cons]
    tauto

def detached (a : Edit n) (children : Rows n) :=
  vertices a.dst (discover a.dst children)

theorem Rooted.vertices_nodup (h : Rooted s e f) : (vertices s f).Nodup := by
  induction h with
  | root => simp [vertices,singleton]
  | @attach t i j prev _ fresh _ ih =>
    have ne : j ∉ vertices s t := fun mem => fresh ((prev.vertices_iff _).mp mem)
    exact (List.Perm.swap _ _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨ne,ih⟩)

theorem detached_nodup (a : Edit n) (c : Rows n) : (detached a c).Nodup :=
  (discover_spec a.dst c).rooted.vertices_nodup

theorem detached_spec (h : Rooted s e f) (del : a.present = false)
    (hit : lookup f.parent a.dst = some a.src)
    {c : Rows n} (hc : edges c = chosen f.links) (v : Vertex n) :
    v ∈ detached a c ↔ v ∈ marked f.seen ∧ v ∉ marked (prune s a f.links).seen := by
  have d := discover_spec a.dst c
  rw [detached,d.rooted.vertices_iff,d.exact_set,hc,h.detached_iff del hit]

def wipe {A : Type} (value : A) (xs : List (Vertex n)) (v : Store n A) :=
  xs.foldl (fun t j => write t j value) v

theorem lookup_wipe {A : Type} (value : A) (xs : List (Vertex n)) (v : Store n A)
    (i : Vertex n) :
    lookup (wipe value xs v) i = if i ∈ xs then value else lookup v i := by
  induction xs generalizing v with
  | nil => simp [wipe]
  | cons j xs ih =>
    change lookup (wipe value xs (write v j value)) i = _
    rw [ih,lookup_write]
    simp only [List.mem_cons]
    split_ifs <;> grind

theorem wipe_marks (h : Rooted s e f) (ds : List (Vertex n))
    (exactD : ∀ v, v ∈ ds ↔ v ∈ marked f.seen ∧ v ∉ marked (prune s a f.links).seen) :
    wipe false ds f.seen = (prune s a f.links).seen := by
  apply marked_injective
  ext v
  have sub : v ∈ marked (prune s a f.links).seen → v ∈ marked f.seen := fun m => (h.prune_spec a).2 m
  have test := exactD v
  simp only [marked,Set.mem_ofPred_eq,lookup_wipe] at sub test ⊢
  split <;> grind

theorem wipe_parents (h : Rooted s e f) (del : a.present = false) (ds : List (Vertex n))
    (exactD : ∀ v, v ∈ ds ↔ v ∈ marked f.seen ∧ v ∉ marked (prune s a f.links).seen) :
    wipe none ds f.parent = (prune s a f.links).parent := by
  apply Vector.ext
  intro i hi
  let j : Vertex n := ⟨i,hi⟩
  change lookup _ j = lookup _ j
  apply Option.ext
  intro k
  rw [lookup_wipe,← (h.prune_spec a).1.link_iff,h.intact_iff del]
  split
  · rename_i mem
    simp [(exactD _).mp mem |>.2]
  · rename_i out
    rw [← h.link_iff]
    exact ⟨fun e => ⟨e,by_contra fun m => out ((exactD _).mpr ⟨h.targets e,m⟩)⟩,And.left⟩

def dropKids (ds : List (Vertex n)) (a : Edit n) (c : Rows n) :=
  wipe [] ds (install c a)

theorem dropKids_eq (h : Rooted s e f) (del : a.present = false)
    (hit : lookup f.parent a.dst = some a.src)
    {c : Rows n} (hc : edges c = chosen f.links) :
    edges (dropKids (detached a c) a c) = chosen (prune s a f.links).links := by
  funext i j
  rw [propext (h.intact_iff del i j)]
  have q : edges (dropKids (detached a c) a c) i j ↔
      i ∉ detached a c ∧ edges (install c a) i j := by
    simp only [edges,dropKids,lookup_wipe]
    split <;> simp_all
  rw [propext q,edges_install,hc]
  apply propext
  constructor
  · rintro ⟨out,last⟩
    have old := delete_le _ del _ _ last
    have live : i ∈ marked (prune s a f.links).seen := by
      by_contra bad
      exact out ((detached_spec h del hit hc i).mpr ⟨h.sources old,bad⟩)
    exact ⟨old,h.prune_closed a del (.inr ⟨i,live,last⟩)⟩
  · rintro ⟨old,live⟩
    have safe := (h.intact_iff del i j).mpr ⟨old,live⟩
    refine ⟨fun m => ((detached_spec h del hit hc i).mp m).2 ((h.prune_spec a).1.sources safe),?_⟩
    exact ((h.lift le_rfl).prune_spec a).1.edges_exist _ _ safe

end Incremental.Reach
