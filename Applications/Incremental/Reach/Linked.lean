import Applications.Incremental.Reach.Siblings

/-! Keep the ordered discovery tree with indexed siblings and reuse
the list backend's crossing, reparenting and observation laws. -/
namespace Incremental.Reach
open Dijkstra.Store
variable {n : Nat}

structure Linked (n : Nat) where
  seen : Marks n
  parent : Pointers n
  kids : Siblings n

theorem Family.Good.owner {s : Vertex n} {e : Edges n} {v : Family n}
    (h : v.Good s e) {j k : Vertex n} (hit : lookup v.parent j = some k)
    (i : Vertex n) : j ∈ lookup v.child i ↔ i = k := by
  obtain ⟨ls,cert,eq,_⟩ := h
  change edges v.child i j ↔ _
  rw [eq]
  change chosen (v.withLinks ls).links i j ↔ _
  rw [cert.rooted.link_iff]
  change lookup v.parent j = some i ↔ _
  simp [hit,eq_comm]

namespace Linked
def finish (kids : Siblings n) (f : Forest n) : Linked n :=
  ⟨f.seen,f.parent,kids.record f.links⟩

def Represents (d : Linked n) (v : Family n) :=
  d.seen = v.seen ∧ d.parent = v.parent ∧ d.kids.Shows v.child

def start (s : Vertex n) (g : Rows n) := finish (.empty n) (discover s g)

theorem start_ok (s : Vertex n) (g : Rows n) :
    Represents (start s g) (Family.init s g) := by
  refine ⟨rfl,rfl,?_⟩
  apply Siblings.finish_shows (old := []) (s := s) (e := edges g)
  · intro i
    simp [Siblings.empty,lookup,Siblings.Chain]
  · funext i j
    simp [edges,lookup,chosen]
  · intro i; simp [lookup]
  · simpa [Forest.withPast] using discover_spec s g

def detach (d : Linked n) (t : Template n) (j : Vertex n) :=
  let start : Forest n := ⟨flag t.seen j,t.parent,[]⟩
  vertices j (d.kids.run n ⟨start,[j]⟩)

def advance (d : Linked n) (t : Template n) (g r : Rows n) (a : Edit n) :=
  if a.present then
    finish d.kids (Agenda.run g n (addition ⟨d.seen,d.parent,[]⟩ a))
  else if lookup d.parent a.dst = some a.src then
    let ds := d.detach t a.dst
    finish (d.kids.cut ds a) (recoverFrom d.seen d.parent g r ds)
  else d

theorem advance_ok {s : Vertex n} {g r : Rows n} {a : Edit n} {d : Linked n} {v : Family n}
    (h : Represents d v) (ok : v.Good s (edges g)) (back : Backward (install g a) r) :
    Represents (d.advance (blankTree n) (install g a) r a)
      (v.advance (blankTree n) (install g a) r a) := by
  have owner := @Family.Good.owner n s (edges g) v ok
  obtain ⟨ls,cert,eq,nd⟩ := ok
  obtain ⟨seen,parent,kids⟩ := h
  unfold advance Family.advance
  rw [seen,parent]
  split
  · rename_i add
    have base := repairTree_spec cert a (cut := fun _ => v.withLinks [])
      (by intros; simp_all)
    rw [repairTree,ite_eq_left add] at base
    refine ⟨rfl,rfl,?_⟩
    apply Siblings.finish_shows kids eq nd (s := s) (e := edges (install g a))
    rw [← Agenda.run_past,← addition_past]
    exact base
  · rename_i del
    have no : a.present = false := by simpa using del
    split
    · rename_i hit
      have ds : d.detach (blankTree n) a.dst = detached a v.child := by
        dsimp only [detach]
        rw [Siblings.run_eq kids nd]
        rfl
      rw [ds]
      obtain ⟨cc,links⟩ := Family.repair_spec cert eq no hit (edges_install g a) back
      refine ⟨rfl,rfl,?_⟩
      exact Siblings.finish_shows (Siblings.cut_shows kids nd a no (owner hit) _)
        links (nd.drop no _) cc
    · exact ⟨seen,parent,kids⟩

end Linked

structure Directory (n : Nat) where
  tree : Linked n
  temp : Template n
  rows : Rows n
  back : Rows n

def Directory.next (d : Directory n) (a : Edit n) : Directory n :=
  let g := install d.rows a
  let r := install d.back (flipEdge a)
  ⟨d.tree.advance d.temp g r a,d.temp,g,r⟩

abbrev linked (s : Vertex n) : Stateful.Ops (edits n) (replacement (Marks n)) where
  State := Directory n
  init g := ⟨Linked.start s g,blankTree n,g,incomingRows g⟩
  observe d := d.tree.seen
  repair d a :=
    let t := d.next a
    (t,t.tree.seen)

def Directory.Agrees (d : Directory n) (v : Branch n) :=
  d.tree.Represents v.tree ∧ d.temp = v.temp ∧ d.rows = v.rows ∧ d.back = v.back

def Directory.Ready (s : Vertex n) (g : Rows n) (d : Directory n) :=
  ∃ v, Branch.Ready s g v ∧ d.Agrees v

variable {s : Vertex n} {g : Rows n} {v : Branch n} {d : Directory n}

theorem Directory.Agrees.next (h : d.Agrees v) (ok : Branch.Ready s g v) (a : Edit n) :
    (d.next a).Agrees (v.next a) := by
  obtain ⟨rep,t,b,r⟩ := h
  obtain ⟨rfl,rev,temp,good⟩ := ok
  simp only [Agrees,Directory.next,Branch.next,t,b,r,temp,and_true]
  exact Linked.advance_ok rep good (rev.install a)

theorem linked_laws (s : Vertex n) :
    Stateful.Laws (answer s) (linked s) (Directory.Ready s) where
  init g := ⟨_,(branched_laws s).init g,Linked.start_ok s g,rfl,rfl,rfl⟩
  repair g d a h := by
    obtain ⟨v,hv,sim⟩ := h
    exact ⟨_,(branched_laws s).repair g v a hv,sim.next hv a⟩
  observe g d h := by
    obtain ⟨v,hv,sim⟩ := h
    exact sim.1.1.trans ((branched_laws s).observe g v hv)
  boundary _ _ _ _ := rfl

theorem linked_history (s : Vertex n) (g : Rows n) (xs : List (Edit n)) :
    let op := linked s
    op.observe (op.replay (op.init g) xs) = answer s (xs.foldl install g) :=
  (linked_laws s).replay g _ ((linked_laws s).init g) xs

theorem same_parents (s : Vertex n) (g : Rows n) (xs : List (Edit n)) :
    let op := linked s
    let old := branched s
    ((op.replay (op.init g) xs).tree.parent) = (old.replay (old.init g) xs).tree.parent := by
  suffices ∀ (g : Rows n) (d : Directory n) (v : Branch n), Branch.Ready s g v →
      d.Agrees v → ((linked s).replay d xs).Agrees ((branched s).replay v xs) from
    (this g _ _ ((branched_laws s).init g) ⟨Linked.start_ok s g,rfl,rfl,rfl⟩).1.2.1
  induction xs with
  | nil => exact fun _ _ _ _ h => h
  | cons a xs ih =>
    intro g d v hv h
    exact ih _ _ _ ((branched_laws s).repair g v a hv) (h.next hv a)

end Incremental.Reach
