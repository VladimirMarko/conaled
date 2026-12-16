import Applications.Incremental.Reach.NewLinks

/-! Clear only the detached part and restore from incoming edges on its boundary. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat} {s : Vertex n} {e : Edges n} {f : Forest n} {a : Edit n}

def border (r : Rows n) (ds : List (Vertex n)) :=
  ds.flatMap fun j => (lookup r j).map (·,j)

theorem border_eq (r : Rows n) (v b : Marks n) (ds : List (Vertex n))
    (m : ∀ i, i ∈ ds ↔ i ∈ marked v ∧ i ∉ marked b) :
    chosen (border r ds) = chosen (incoming r v b) := by
  funext i j
  apply propext
  rw [incoming_iff]
  simp [border,chosen,m,edges,and_assoc]

def recoverFrom (seen : Marks n) (parent : Store n (Option (Vertex n)))
    (g r : Rows n) (ds : List (Vertex n)) :=
  let b := wipe false ds seen
  let t : Forest n := ⟨b,wipe none ds parent,[]⟩
  Agenda.run g n (enter b (border r ds) ⟨t,[]⟩)

def Family.repair (d : Family n) (g r : Rows n) (ds : List (Vertex n)) :=
  recoverFrom d.seen d.parent g r ds

theorem Family.repair_spec {g r : Rows n} {d : Family n} {ls : List (Arc n)}
    (h : Certified s e (d.withLinks ls)) (hc : edges d.child = chosen ls)
    (del : a.present = false) (hit : lookup d.parent a.dst = some a.src)
    (hg : edges g = revise e a) (back : Backward g r) :
    let past := (prune s a ls).links
    let ds := detached a d.child
    Certified s (edges g) ((d.repair g r ds).withPast past) ∧
      edges (dropKids ds a d.child) = chosen past := by
  intro past ds
  have m := detached_spec h.rooted del hit hc
  have seen := wipe_marks h.rooted ds m
  have parent := wipe_parents h.rooted del ds m
  have cert := (recover_spec hg back h del (border r ds) (border_eq r _ _ ds m)).1
  refine ⟨?_,dropKids_eq h.rooted del hit hc⟩
  change wipe false ds d.seen = (prune s a ls).seen at seen
  change wipe none ds d.parent = (prune s a ls).parent at parent
  simp only [repair,recoverFrom,seen,parent,← Agenda.run_past,← Agenda.enter_past]
  exact cert

structure Template (n : Nat) where
  seen : Marks n
  parent : Store n (Option (Vertex n))

def blankTree (n : Nat) : Template n := ⟨clear n,Vector.replicate n none⟩

def Template.belowCut (t : Template n) (j : Vertex n) (c : Rows n) :=
  let start : Forest n := ⟨flag t.seen j,t.parent,[]⟩
  vertices j (Agenda.run c n ⟨start,[j]⟩)

def Family.cut (d : Family n) (t : Template n) (g r : Rows n) (a : Edit n) :=
  let ds := t.belowCut a.dst d.child
  finish (dropKids ds a d.child) (d.repair g r ds)

def Family.advance (d : Family n) (t : Template n) (g r : Rows n) (a : Edit n) :=
  if a.present then finish d.child (Agenda.run g n (addition (d.withLinks []) a))
  else if lookup d.parent a.dst = some a.src then d.cut t g r a
  else d

theorem Family.advance_good {d : Family n} {g r : Rows n} (h : Good s (edges g) d)
    (back : Backward (install g a) r) :
    Good s (edges (install g a)) (d.advance (blankTree n) (install g a) r a) := by
  obtain ⟨ls,cert,exactC,rows⟩ := h
  let cut := fun (_ : Unit) =>
    (d.repair (install g a) r (detached a d.child)).withPast (prune s a ls).links
  have b := repairTree_spec cert a (cut := cut)
    (fun del hit => (repair_spec cert exactC del hit (edges_install g a) back).1)
  unfold advance
  split
  · rename_i add
    apply finish_good exactC rows
    rw [← Agenda.run_past, ← addition_past]
    rw [repairTree,ite_eq_left add] at b
    exact b
  · rename_i del
    have no : a.present = false := by simpa using del
    split
    · rename_i hit
      have ready := repair_spec cert exactC no hit (edges_install g a) back
      exact finish_good ready.2 (rows.drop no _) ready.1
    · rename_i miss
      have out : lookup (d.withLinks ls).parent a.dst ≠ some a.src := miss
      rw [repairTree,ite_eq_right del,ite_eq_right out] at b
      exact ⟨ls,b,exactC,rows⟩

structure Branch (n : Nat) where
  tree : Family n
  temp : Template n
  rows : Rows n
  back : Rows n

def Branch.Ready (s : Vertex n) (g : Rows n) (d : Branch n) :=
  d.rows = g ∧ Backward g d.back ∧ d.temp = blankTree n ∧ d.tree.Good s (edges g)

def Branch.next (d : Branch n) (a : Edit n) : Branch n :=
  let g := install d.rows a
  let r := install d.back (flipEdge a)
  ⟨d.tree.advance d.temp g r a,d.temp,g,r⟩

abbrev branched (s : Vertex n) : Stateful.Ops (edits n) (replacement (Marks n)) where
  State := Branch n
  init g := ⟨Family.init s g,blankTree n,g,incomingRows g⟩
  observe d := d.tree.seen
  repair d a :=
    let t := d.next a
    (t,t.tree.seen)

theorem branched_laws (s : Vertex n) :
    Stateful.Laws (answer s) (branched s) (Branch.Ready s) where
  init g := ⟨rfl,incomingRows_spec g,rfl,Family.init_good s g⟩
  repair g d a h := by
    obtain ⟨rfl,rev,temp,good⟩ := h
    refine ⟨rfl,rev.install a,temp,?_⟩
    simp only [Branch.next,temp]
    exact Family.advance_good good (rev.install a)
  observe g d h := by
    obtain ⟨ls,cert,_⟩ := h.2.2.2
    exact marked_injective (cert.exact_set.trans (marked_answer s g).symm)
  boundary _ _ _ _ := rfl

theorem branched_history (s : Vertex n) (g : Rows n) (xs : List (Edit n)) :
    let op := branched s
    op.observe (op.replay (op.init g) xs) = answer s (xs.foldl install g) :=
  (branched_laws s).replay g _ ((branched_laws s).init g) xs

end Incremental.Reach
