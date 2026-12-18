import Applications.Incremental.Reach.History

/-! Deletion can reuse marks when the new graph exhibits direct support.
Otherwise the existing local stack strategy falls back to restart. -/
namespace Incremental.Reach.Shortcut
open Dijkstra.Store Relation Growth
variable {n : Nat}

/-- Inspect the post-edit source row only on a deletion from a live vertex. -/
def keep (s : Vertex n) (g : Rows n) (v : Marks n) (a : Edit n) : Bool :=
  !a.present && (!lookup v a.src || (lookup g s).contains a.dst)

theorem safe {s : Vertex n} {g : Rows n} {v : Marks n} {a : Edit n}
    (h : marked v = paths s (edges g)) (yes : keep s (install g a) v a) :
    marked v = paths s (edges (install g a)) := by
  simp only [keep,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,List.contains_iff_mem] at yes
  rw [h,edges_install]
  symm
  apply (unchanged_delete _ _ yes.1).mpr
  rcases yes.2 with away | edge
  · left
    rw [← h]
    simp [marked,away]
  · right; left
    rw [← edges_install]
    exact ReflTransGen.tail .refl edge

def advance (s : Vertex n) (g : Rows n) (v : Marks n) (a : Edit n) :
    Run (Marks n) Traffic :=
  if keep s g v a then ⟨⟨v,0⟩,0⟩ else Strategy.localStack.advance s g v a

abbrev ops (s : Vertex n) : Stateful.Ops (edits n) (replacement (Marks n)) where
  State := State n
  init := (maintain .rebuild s).init
  observe z := z.seen
  repair z a :=
    let g := install z.graph a
    let v := (advance s g z.seen a).answer
    (⟨g,v⟩,v)

theorem correct (s : Vertex n) : Stateful.Laws (answer s) (ops s) (Ready s) where
  init := (laws .rebuild s).init
  repair g z a h := by
    obtain ⟨rfl,e⟩ := h
    refine ⟨rfl,?_⟩
    change marked (advance s (install z.graph a) z.seen a).answer = _
    unfold advance
    split
    · exact safe e ‹_›
    · exact Strategy.localStack.advance_eq s _ _ a e
  observe := (laws .rebuild s).observe
  boundary _ _ _ _ := rfl

theorem replay (s : Vertex n) (g : Rows n) (ds : List (Edit n)) :
    (ops s).observe ((ops s).replay ((ops s).init g) ds) =
      (restart s (ds.foldl install g)).answer := by
  refine ((correct s).replay g _ ((correct s).init g) ds).trans ?_
  exact marked_injective ((marked_answer _ _).trans (restart_eq s _).1.symm)

end Incremental.Reach.Shortcut
