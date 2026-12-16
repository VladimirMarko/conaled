import Applications.Incremental.Reach.Adjacency

/-! Maintain both ordered graph directions for the linked discovery tree. -/
namespace Incremental.Reach
open Dijkstra.Store Siblings
variable {n : Nat}

abbrev IndexedRows (n : Nat) := Store n (Adjacency n)

namespace IndexedRows

def Represents (v : IndexedRows n) (g : Rows n) :=
  ∀ i, Adjacency.Represents (lookup v i) (lookup g i)

def prepare (g : Rows n) : IndexedRows n := g.map Adjacency.build

theorem prepare_ok (g : Rows n) : Represents (prepare g) g := by
  intro i
  simpa [prepare,lookup] using Adjacency.build_ok (lookup g i)

def edit (v : IndexedRows n) (a : Edit n) :=
  write v a.src (Adjacency.update a.dst a.present (lookup v a.src))

theorem edit_ok {v : IndexedRows n} {g : Rows n} (h : Represents v g) (a : Edit n) :
    Represents (edit v a) (install g a) := by
  intro i
  simp only [edit,install,lookup_write]
  split
  · exact Adjacency.update_ok (h _) _ _
  · exact h _

def run (v : IndexedRows n) : Nat → Agenda n → Forest n
  | 0,z => z.forest
  | _+1,⟨t,[]⟩ => t
  | k+1,⟨t,i::q⟩ =>
    let z := (⟨t,q⟩ : Agenda n)
    run v k (match lookup v i with
      | .repeated xs => Agenda.grow i xs z
      | .indexed d => Siblings.grow d.next i n d.head z)

theorem run_eq {v : IndexedRows n} {g : Rows n} (h : Represents v g)
    (k : Nat) (z : Agenda n) : run v k z = Agenda.run g k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t,_|⟨i,q⟩⟩ := z
    · rfl
    rw [run,Agenda.run,ih]
    have hv := h i
    cases e : lookup v i with
    | repeated xs =>
      rw [e] at hv
      rw [show xs = lookup g i from hv]
    | indexed d =>
      rw [e] at hv
      change d.Shows (lookup g i) at hv
      dsimp only
      have l : (lookup g i).length ≤ n := by simpa using hv.nodup.length_le_card
      rw [hv.head,grow_eq hv.chain i _ l]

def links (j : Vertex n) (q : Pointers n) : Nat → Option (Vertex n) → List (Arc n)
  | 0,_ | _+1,none => []
  | k+1,some i => (i,j)::links j q k (lookup q i)

theorem links_eq {p q : Pointers n} {xs : List (Vertex n)} {b : Option (Vertex n)}
    (h : Chain p q b xs) (j : Vertex n) {k : Nat} (bound : xs.length ≤ k) :
    links j q k xs.head? = xs.map (·,j) := by
  induction xs generalizing b k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at bound
    | succ k =>
      simp only [Chain] at h
      simp only [List.head?_cons,links,h.2.1,List.map_cons]
      rw [ih h.2.2 (by simpa using bound)]

def incomingAt (r : IndexedRows n) (j : Vertex n) :=
  match lookup r j with
  | .repeated xs => xs.map (·,j)
  | .indexed d => links j d.next n d.head

theorem incoming_eq {v : IndexedRows n} {r : Rows n} (h : Represents v r) :
    incomingAt v = fun j => (lookup r j).map (·,j) := by
  funext j
  have hv := h j
  unfold incomingAt
  cases e : lookup v j with
  | repeated xs =>
    rw [e] at hv
    rw [show xs = lookup r j from hv]
  | indexed d =>
    rw [e] at hv
    change d.Shows (lookup r j) at hv
    dsimp only
    rw [hv.head]
    exact links_eq hv.chain j (by simpa using hv.nodup.length_le_card)

def advance (d : Linked n) (t : Template n) (g r : IndexedRows n) (a : Edit n) :=
  if a.present then
    Linked.finish d.kids (run g n (addition ⟨d.seen,d.parent,[]⟩ a))
  else if lookup d.parent a.dst = some a.src then
    let ds := d.detach t a.dst
    let b := wipe false ds d.seen
    let cleared : Forest n := ⟨b,wipe none ds d.parent,[]⟩
    let recovered := run g n (enter b (ds.flatMap (incomingAt r)) ⟨cleared,[]⟩)
    Linked.finish (d.kids.cut ds a) recovered
  else d

theorem advance_eq {v w : IndexedRows n} {g r : Rows n}
    (hv : Represents v g) (hw : Represents w r) (d : Linked n) (t : Template n) (a : Edit n) :
    advance d t v w a = d.advance t g r a := by
  simp only [advance,Linked.advance,run_eq hv,incoming_eq hw,recoverFrom,border]

end IndexedRows

structure IndexedGraph (n : Nat) where
  tree : Linked n
  temp : Template n
  rows : IndexedRows n
  back : IndexedRows n

namespace IndexedGraph
open IndexedRows
def Represents (z : IndexedGraph n) (d : Directory n) :=
  z.tree = d.tree ∧ z.temp = d.temp ∧ IndexedRows.Represents z.rows d.rows ∧
    IndexedRows.Represents z.back d.back

def next (z : IndexedGraph n) (a : Edit n) : IndexedGraph n :=
  let g := edit z.rows a
  let r := edit z.back (flipEdge a)
  ⟨advance z.tree z.temp g r a,z.temp,g,r⟩

theorem next_ok {z : IndexedGraph n} {d : Directory n} (h : Represents z d) (a : Edit n) :
    Represents (z.next a) (d.next a) := by
  have hg := edit_ok h.2.2.1 a
  have hr := edit_ok h.2.2.2 (flipEdge a)
  refine ⟨?_,h.2.1,hg,hr⟩
  simp only [next,Directory.next,h.1,h.2.1,advance_eq hg hr]

def init (s : Vertex n) (g : Rows n) : IndexedGraph n :=
  let r := incomingRows g
  ⟨Linked.start s g,blankTree n,prepare g,prepare r⟩

theorem init_ok (s : Vertex n) (g : Rows n) : Represents (init s g) ((linked s).init g) :=
  ⟨rfl,rfl,prepare_ok _,prepare_ok _⟩

def Ready (s : Vertex n) (g : Rows n) (z : IndexedGraph n) :=
  ∃ d, Directory.Ready s g d ∧ z.Represents d

end IndexedGraph

abbrev indexed (s : Vertex n) : Stateful.Ops (edits n) (replacement (Marks n)) where
  State := IndexedGraph n
  init := IndexedGraph.init s
  observe z := z.tree.seen
  repair z a :=
    let d := z.next a
    (d,d.tree.seen)

theorem indexed_laws (s : Vertex n) :
    Stateful.Laws (answer s) (indexed s) (IndexedGraph.Ready s) where
  init g := ⟨_,(linked_laws s).init g,IndexedGraph.init_ok s g⟩
  repair g z e h := by
    obtain ⟨d,hd,sim⟩ := h
    exact ⟨_,(linked_laws s).repair g d e hd,IndexedGraph.next_ok sim e⟩
  observe g z h := by
    obtain ⟨d,hd,sim⟩ := h
    exact (congrArg Linked.seen sim.1).trans ((linked_laws s).observe g d hd)
  boundary _ _ _ _ := rfl

theorem indexed_history (s : Vertex n) (g : Rows n) (es : List (Edit n)) :
    let op := indexed s
    op.observe (op.replay (op.init g) es) = answer s (es.foldl install g) :=
  (indexed_laws s).replay g _ ((indexed_laws s).init g) es

theorem indexed_replay (s : Vertex n) (g : Rows n) (es : List (Edit n)) :
    let op := indexed s
    let ref := linked s
    IndexedGraph.Represents (op.replay (op.init g) es) (ref.replay (ref.init g) es) := by
  suffices ∀ z d, IndexedGraph.Represents z d →
      IndexedGraph.Represents ((indexed s).replay z es) ((linked s).replay d es) from
    this _ _ (IndexedGraph.init_ok s g)
  induction es with
  | nil => exact fun _ _ h => h
  | cons a es ih => exact fun _ _ h => ih _ _ (IndexedGraph.next_ok h a)

end Incremental.Reach
