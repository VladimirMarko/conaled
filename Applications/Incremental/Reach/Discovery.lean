import Applications.Incremental.Reach.Forest

/-! Project a stack with parent links to ordinary mark-on-push search.
Both deletion policies share the bypass and insertion code. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat}
variable {s : Vertex n} {e : Edges n} {f : Forest n}

structure Agenda (n : Nat) where
  forest : Forest n
  todo : List (Vertex n)

namespace Agenda
def forget (z : Agenda n) : Work n := ⟨z.forest.seen,z.todo⟩

def add (i j : Vertex n) (z : Agenda n) : Agenda n :=
  if lookup z.forest.seen j then z else ⟨z.forest.attach i j,j::z.todo⟩

@[simp] theorem forget_add (i j : Vertex n) (z : Agenda n) :
    (add i j z).forget = push z.forget j := by
  simp only [add,forget,push]
  by_cases h : lookup z.forest.seen j = true <;> simp [h,Forest.attach]

def grow (i : Vertex n) : List (Vertex n) → Agenda n → Agenda n
  | [],z => z
  | j::row,z => grow i row (add i j z)

theorem forget_grow (i : Vertex n) (row : List (Vertex n)) (z : Agenda n) :
    (grow i row z).forget = (expand row z.forget).1 := by
  induction row generalizing z with
  | nil => rfl
  | cons j row ih => simp only [grow,ih,forget_add,expand]

theorem rooted_grow (i : Vertex n) (row : List (Vertex n)) (z : Agenda n)
    (h : Rooted s e z.forest) (p : i ∈ marked z.forest.seen) (r : ∀ j ∈ row, e i j) :
    Rooted s e (grow i row z).forest := by
  induction row generalizing z with
  | nil => exact h
  | cons j row ih =>
    refine ih (add i j z) ?_ ?_ (fun k hk => r k (List.mem_cons_of_mem _ hk))
    · unfold add
      split
      · exact h
      · exact .attach h p (by assumption) (r _ List.mem_cons_self)
    · unfold add
      split
      · exact p
      · exact (mem_flag _ _ _).mpr (.inr p)

def run (g : Rows n) : Nat → Agenda n → Forest n
  | 0,z => z.forest
  | _+1,⟨t,[]⟩ => t
  | fuel+1,⟨t,i::q⟩ => run g fuel (grow i (lookup g i) ⟨t,q⟩)

theorem forget_run (g : Rows n) (fuel : Nat) (z : Agenda n) :
    (run g fuel z).seen = (drain g fuel z.forget).answer := by
  induction fuel generalizing z with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t,_|⟨i,q⟩⟩ := z
    · rfl
    · rw [run,ih,forget_grow]
      rfl

theorem rooted_run (g : Rows n) (fuel : Nat) (z : Agenda n)
    (h : Rooted s (edges g) z.forest) (p : Pending z.forget) :
    Rooted s (edges g) (run g fuel z) := by
  induction fuel generalizing z with
  | zero => exact h
  | succ k ih =>
    obtain ⟨t,_|⟨i,q⟩⟩ := z
    · exact h
    · refine ih _ (rooted_grow i _ _ h (p _ List.mem_cons_self) (fun _ m => m)) ?_
      rw [forget_grow]
      exact (expand_spec _ _).1.pending (fun j hj => p _ (List.mem_cons_of_mem _ hj))

end Agenda

structure Certified (s : Vertex n) (e : Edges n) (f : Forest n) : Prop where
  rooted : Rooted s e f
  exact_set : marked f.seen = paths s e

def discover (s : Vertex n) (g : Rows n) := Agenda.run g n ⟨singleton s,[s]⟩

theorem discover_spec (s : Vertex n) (g : Rows n) : Certified s (edges g) (discover s g) := by
  refine ⟨Agenda.rooted_run _ _ _ .root ?_,?_⟩
  · simp [Pending,Agenda.forget,singleton,mem_flag]
  · unfold discover
    rw [Agenda.forget_run]
    simpa [restart,push,clear,lookup,Agenda.forget,singleton] using (restart_eq s g).1

def addition (t : Forest n) (a : Edit n) : Agenda n :=
  if lookup t.seen a.src then Agenda.add a.src a.dst ⟨t,[]⟩ else ⟨t,[]⟩

theorem addition_forget (t : Forest n) (a : Edit n) :
    (addition t a).forget = seed t.seen a := by
  unfold addition seed
  split
  · rw [Agenda.forget_add]; rfl
  · rfl

theorem addition_rooted (h : Rooted s e f) (a : Edit n) (add : a.present = true) :
    Rooted s (revise e a) (addition f a).forest := by
  have old : Rooted s (revise e a) f := h.transport (fun i j _ => insert_le e add i j)
  unfold addition
  split
  · rename_i seen
    unfold Agenda.add
    split
    · exact old
    · exact .attach old seen (by assumption) (by simp [revise,add])
  · exact old

def repairTree (cut : Unit → Forest n) (g : Rows n) (t : Forest n) (a : Edit n) : Forest n :=
  if a.present then Agenda.run g n (addition t a)
  else if lookup t.parent a.dst = some a.src then cut ()
  else t

theorem repairTree_spec {g : Rows n} (h : Certified s (edges g) f) (a : Edit n)
    {cut : Unit → Forest n}
    (hc : a.present = false → lookup f.parent a.dst = some a.src →
      Certified s (edges (install g a)) (cut ())) :
    Certified s (edges (install g a)) (repairTree cut (install g a) f a) := by
  unfold repairTree
  split
  · rename_i add
    obtain ⟨valid,cap⟩ := seed_spec h.exact_set add
    rw [← addition_forget,← edges_install] at valid
    rw [← addition_forget] at cap
    refine ⟨Agenda.rooted_run _ _ _ ?_ valid.pending,?_⟩
    · rw [edges_install]
      exact addition_rooted h.rooted a add
    · rw [Agenda.forget_run]
      exact (drain_spec n _ valid (by rw [cap]; omega)).1
  · rename_i del
    split
    · exact hc (by simpa using del) (by assumption)
    · rename_i out
      rw [edges_install]
      have good := h.rooted.bypass a out
      refine ⟨good,le_antisymm good.sound ?_⟩
      rw [h.exact_set]
      exact paths_mono _ (delete_le _ (by simpa using del))

def rebuildOnCut (s : Vertex n) (g : Rows n) (t : Forest n) (a : Edit n) : Forest n :=
  repairTree (fun _ => discover s g) g t a

theorem fallback_spec {g : Rows n} (h : Certified s (edges g) f) (a : Edit n) :
    Certified s (edges (install g a)) (rebuildOnCut s (install g a) f a) := by
  exact repairTree_spec h a (fun _ _ => discover_spec _ _)

end Incremental.Reach
