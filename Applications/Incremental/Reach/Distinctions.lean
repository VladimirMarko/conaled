import Applications.Incremental.Reach.Semantics
import Applications.Incremental.Future

/-! With arbitrary insertions and deletions, isolate the effect
of an edge by controlling the other incoming edges at its target. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat}

def relevant (s : Vertex n) (e : Edges n) : Edges n :=
  fun u v => v ≠ s ∧ u ≠ v ∧ e u v

theorem paths_relevant (s : Vertex n) (e : Edges n) :
    paths s (relevant s e) = paths s e := by
  refine le_antisymm (paths_mono s (fun _ _ h => h.2.2)) ?_
  intro v hv
  induction hv with
  | refl => exact .refl
  | @tail i j _ last ih =>
    by_cases a : j = s
    · subst j; exact .refl
    by_cases b : i = j
    · subst j; exact ih
    exact ReflTransGen.tail ih ⟨a,b,last⟩

theorem relevant_stable (s : Vertex n) :
    Future.Stable revise (paths s) (relevant s) where
  read a b h := by rw [← paths_relevant s a,h,paths_relevant]
  next d a b h := by
    funext i j
    have eq := congrFun (congrFun h i) j
    simp only [relevant,revise] at *
    split <;> simp_all

def cut (u v : Vertex n) (l : List (Vertex n)) : List (Edit n) :=
  (l.filter (· != u)).map fun i => ⟨i,v,false⟩

theorem cut_eq (u v i : Vertex n) (l : List (Vertex n)) (e : Edges n) :
    (cut u v l).foldl revise e i v ↔ e i v ∧ (i = u ∨ i ∉ l) := by
  induction l generalizing e with
  | nil => simp [cut]
  | cons a l ih =>
    by_cases h : a = u
    · subst a; simp [cut] at ih ⊢; rw [ih]; tauto
    · rw [show cut u v (a::l) = ⟨a,v,false⟩ :: cut u v l by simp [cut,h],List.foldl_cons,ih]
      simp [revise,List.mem_cons]
      grind

def probe (s u v : Vertex n) : List (Edit n) :=
  cut u v (List.finRange n) ++ [⟨s,u,true⟩]

theorem probe_eq (s u v : Vertex n) (e : Edges n) (a : v ≠ s) (b : u ≠ v) :
    v ∈ Future.answers revise (paths s) e (probe s u v) ↔ e u v := by
  let g := (probe s u v).foldl revise e
  have eq (i : Vertex n) : g i v ↔ e i v ∧ i = u := by
    simp [g,probe,revise,Ne.symm b,cut_eq]
  have first : g s u := by simp [g,probe,revise]
  change ReflTransGen g s v ↔ _
  constructor
  · intro h
    rcases h.cases_tail with rfl|⟨i,_,he⟩
    · contradiction
    obtain ⟨old,rfl⟩ := (eq i).mp he
    exact old
  · intro h
    exact (ReflTransGen.tail .refl first).tail ((eq u).mpr ⟨h,rfl⟩)

theorem answers_eq_iff (s : Vertex n) (e f : Edges n) :
    Future.answers revise (paths s) e = Future.answers revise (paths s) f ↔
    relevant s e = relevant s f := by
  refine ⟨fun h => ?_,fun h => (relevant_stable s).least h⟩
  funext u v
  by_cases a : v = s
  · simp [relevant,a]
  by_cases b : u = v
  · simp [relevant,b]
  simp only [relevant,← probe_eq s u v e a b,← probe_eq s u v f a b,h]

end Incremental.Reach
