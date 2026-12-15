import Applications.Incremental.Reach.Stack
import Applications.Incremental.Pass

/-! Two schedules with and without retained marks. All four publish
a replacement vector. Deletion always starts over. -/
namespace Incremental.Reach
open Dijkstra.Store Relation Incremental.Growth
variable {n : Nat}

inductive Strategy where
  | bottom | warm | rebuild | localStack
  deriving Repr, DecidableEq

def Strategy.start (p : Strategy) (s : Vertex n) (g : Rows n) : Run (Marks n) Traffic :=
  match p with
  | .bottom | .warm => solve s g (clear n)
  | .rebuild | .localStack => ⟨restart s g,0⟩

theorem bottom_eq (s : Vertex n) (g : Rows n) :
    marked (solve s g (clear n)).answer = paths s (edges g) := by
  refine (solve_eq _ _ _ ?_).1
  rw [marked_clear]
  exact ⟨bot_le,bot_le⟩

theorem Strategy.start_eq (p : Strategy) (s : Vertex n) (g : Rows n) :
    marked (p.start s g).answer = paths s (edges g) := by
  cases p
  · exact bottom_eq _ _
  · exact bottom_eq _ _
  · exact (restart_eq _ _).1
  · exact (restart_eq _ _).1

def Strategy.advance (p : Strategy) (s : Vertex n) (g : Rows n) (v : Marks n)
    (a : Edit n) : Run (Marks n) Traffic :=
  if a.present then
    match p with
    | .warm => solve s g v
    | .localStack => ⟨drain g n (seed v a),0⟩
    | _ => p.start s g
  else p.start s g

theorem Strategy.advance_eq (p : Strategy) (s : Vertex n) (g : Rows n) (v : Marks n)
    (a : Edit n) (h : marked v = paths s (edges g)) :
    let u := install g a
    marked (p.advance s u v a).answer = paths s (edges u) := by
  simp only [advance]
  split
  · rename_i add
    cases p with
    | bottom | rebuild => exact start_eq _ _ _
    | localStack => exact (drain_seed (edges_install g a) h add).1
    | warm =>
      apply (solve_eq _ _ _ ?_).1
      rw [h,edges_install]
      exact insertion_seed _ _ add
  · exact start_eq _ _ _

structure State (n : Nat) where
  graph : Rows n
  seen : Marks n

def update (p : Strategy) (s : Vertex n) (z : State n) (a : Edit n) :
    State n × Run (Marks n) Traffic :=
  let g := install z.graph a
  let r := p.advance s g z.seen a
  (⟨g,r.answer⟩,r)

noncomputable def answer (s : Vertex n) (g : Rows n) : Marks n := by
  classical
  exact Vector.ofFn fun i => decide (i ∈ paths s (edges g))

theorem marked_answer (s : Vertex n) (g : Rows n) :
    marked (answer s g) = paths s (edges g) := by
  classical
  ext i
  simp [answer,marked,lookup]

abbrev edits (n : Nat) : ChangeObj := ⟨Rows n,Edit n,install⟩

abbrev maintain (p : Strategy) (s : Vertex n) :
    Stateful.Ops (edits n) (replacement (Marks n)) where
  State := State n
  init g := ⟨g,(p.start s g).answer⟩
  observe z := z.seen
  repair z a :=
    let t := (update p s z a).1
    (t,t.seen)

def Ready (s : Vertex n) (g : Rows n) (z : State n) :=
  z.graph = g ∧ marked z.seen = paths s (edges g)

theorem laws (p : Strategy) (s : Vertex n) :
    Stateful.Laws (answer s) (maintain p s) (Ready s) where
  init g := ⟨rfl,p.start_eq s g⟩
  repair g z a h := by
    obtain ⟨rfl,e⟩ := h
    exact ⟨rfl,p.advance_eq _ _ _ _ e⟩
  observe g z h := marked_injective (h.2.trans (marked_answer s g).symm)
  boundary _ _ _ _ := rfl

theorem history (p : Strategy) (s : Vertex n) (g : Rows n) (ps : List (Edit n)) :
    let op := maintain p s
    marked (op.observe (op.replay (op.init g) ps)) =
      paths s (ps.foldl revise (edges g)) := by
  have e (u : Rows n) (ds : List (Edit n)) :
      edges (ds.foldl install u) = ds.foldl revise (edges u) := by
    induction ds generalizing u with
    | nil => rfl
    | cons d ds ih => simp only [List.foldl_cons,ih,edges_install]
  have r := (laws p s).replay g _ ((laws p s).init g) ps
  exact (congrArg marked r).trans ((marked_answer _ _).trans (congrArg (paths s) (e g ps)))

end Incremental.Reach
