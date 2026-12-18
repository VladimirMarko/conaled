import Applications.Incremental.Reach.Distinctions
import Applications.Incremental.Reach.Stack

/-! For insertion-only histories, keep the effect of activating each vertex.
A single source edge tests a whole row. -/
namespace Incremental.Reach.Insertion
open Relation
variable {n : Nat}

def add (e : Edges n) (p : Vertex n × Vertex n) : Edges n :=
  revise e ⟨p.1,p.2,true⟩

theorem via (e : Edges n) (s u v w : Vertex n) :
    w ∈ paths s (add e (u,v)) ↔
      w ∈ paths s e ∨ u ∈ paths s e ∧ w ∈ paths v e := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl .refl
    | @tail i j _ last ih =>
      by_cases hit : i = u ∧ j = v
      · obtain ⟨rfl,rfl⟩ := hit
        exact .inr ⟨ih.elim id And.left,.refl⟩
      have edge : e i j := by simpa [add,revise,hit] using last
      rcases ih with old | ⟨live,post⟩
      · exact .inl (ReflTransGen.tail old edge)
      · exact .inr ⟨live,ReflTransGen.tail post edge⟩
  · have inc : e ≤ add e (u,v) := insert_le e rfl
    rintro (old | ⟨live,post⟩)
    · exact paths_mono s inc old
    · exact (ReflTransGen.tail (paths_mono s inc live)
        (show add e (u,v) u v by simp [add,revise])).trans (paths_mono v inc post)

def rows (s : Vertex n) (e : Edges n) (x : Vertex n) : Set (Vertex n) :=
  paths s e ∪ paths x e

theorem activate (s x : Vertex n) (e : Edges n) :
    paths s (add e (s,x)) = rows s e x := by
  ext w
  exact (via e s s x w).trans (by simp [show s ∈ paths s e from .refl,rows])

theorem update (s x u v w : Vertex n) (e : Edges n) :
    w ∈ rows s (add e (u,v)) x ↔
      w ∈ rows s e x ∨ u ∈ rows s e x ∧ w ∈ rows s e v := by
  simp only [rows,Set.mem_union,via]
  tauto

theorem stable (s : Vertex n) : Future.Stable add (paths s) (rows s) where
  read a b h := by simpa [rows] using congrFun h s
  next := by
    rintro ⟨u,v⟩ a b h
    funext x
    ext w
    rw [update,update,h]

theorem exact_rows (s : Vertex n) (e f : Edges n) :
    Future.answers add (paths s) e = Future.answers add (paths s) f ↔
      rows s e = rows s f := by
  refine ⟨fun h => ?_,fun h => (stable s).least h⟩
  funext x
  rw [← activate,← activate]
  exact congrFun h [(s,x)]

/-- One executable probe. Construct only the rows requested. -/
def test (s : Vertex n) (g : Rows n) (x : Vertex n) : Marks n :=
  (restart s (install g ⟨s,x,true⟩)).answer

theorem test_eq (s : Vertex n) (g : Rows n) (x : Vertex n) :
    marked (test s g x) = rows s (edges g) x := by
  unfold test
  rw [(restart_eq _ _).1,edges_install]
  exact activate _ _ _

def distinguish (s : Vertex n) (g h : Rows n) : Option (Vertex n) :=
  (List.finRange n).find? fun x => test s g x != test s h x

theorem none_iff (s : Vertex n) (g h : Rows n) :
    distinguish s g h = none ↔
      Future.answers add (paths s) (edges g) = Future.answers add (paths s) (edges h) := by
  rw [exact_rows,funext_iff]
  simp only [distinguish,List.find?_eq_none,List.mem_finRange,true_implies]
  apply forall_congr'
  intro x
  rw [← test_eq,← test_eq,marked_injective.eq_iff]
  simp

theorem witness {s x : Vertex n} {g h : Rows n} (d : distinguish s g h = some x) :
    paths s (add (edges g) (s,x)) ≠ paths s (add (edges h) (s,x)) := by
  rw [activate,activate,← test_eq,← test_eq,Ne,marked_injective.eq_iff]
  simpa using List.find?_some d

end Incremental.Reach.Insertion
